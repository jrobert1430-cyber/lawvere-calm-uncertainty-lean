import LawvereCalm.Moduli

/-!
# Scale-Aware Quantitative Lawvere–CALM Coordination-Frequency Trade-Off

We model an asynchronous grow-only (monotone-state-accumulating) multi-replica distributed
system over a `LawverePoset` `X`, evaluating a query `Q : X → Y` speculatively on local
replica states between global coordination barriers occurring at frequency `f_coord > 0`.

## Model
- Between two consecutive global barriers (window duration `1 / f_coord`), concurrent
  unmerged updates arriving at aggregate `ldist`-rate `r ≥ 0` accumulate a concurrent
  unmerged state delta of at most `Δ = r / f_coord` (by directed triangle-inequality
  subadditivity over the partition).
- Formally, a valid speculative evaluation witnesses a local state `x` and a merged
  post-barrier global state `x'` with `x ≤ x'` (grow-only accumulation) and
  `ldist x' x ≤ Δ` (unmerged concurrent mass budget `Δ`).
- The **speculative retraction error** incurred by the replica when merging `x ↦ x'` is
  `ldist (Q x) (Q x')`.

## Main Theorems
1. `speculative_retraction_le_scale`: Every valid speculative execution with concurrent
   unmerged mass `≤ Δ = r / f_coord` obeys
     `ldist (Q x) (Q x') ≤ κ_Δ(Q) * (r / f_coord) ≤ κ(Q) * (r / f_coord)`.
2. `adversarial_two_partition_lower_bound`: Tightness! For every `η < κ_Δ(Q) * (r / f_coord)`
   (with `κ_Δ(Q) > 0`), there exists a valid two-partition concurrent schedule `(x, x')`
   with `x ≤ x'` and `ldist x' x ≤ r / f_coord` whose speculative retraction strictly
   exceeds `η`. Hence the worst-case retraction satisfies the **exact uncertainty product**:
     `sup_sched (retraction) * f_coord = κ_Δ(Q) * r`.
3. `coordination_frequency_lower_bound`: Any system guaranteeing worst-case retraction
   `≤ ε` (with `0 < ε`) at aggregate write rate `r > 0` must coordinate at frequency
     `f_coord ≥ κ_Δ(Q) * r / ε` (where `Δ = r / f_coord`).
4. `boolean_calm_recovery`: When `κ(Q) = 0` (`Monotone Q`), speculative retraction is
   identically `0` at EVERY finite or zero coordination frequency (zero coordination needed).
5. `positive_homogeneous_scale_invariance`: On a positively homogeneous query (where scaling
   the state scales both `ldist` and `Q` linearly), `κ_Δ(Q) = κ(Q)` identically for all `Δ > 0`.
-/

namespace LawvereCalm

section CoordinationModel

variable {X Y : Type*} [LawverePoset X] [LawverePoset Y]

/-- A valid speculative evaluation in an asynchronous grow-only system between barriers:
a local replica state `x_local` and the merged global state `x_merged` satisfying
grow-only monotonicity `x_local ≤ x_merged` and concurrent unmerged mass budget
`ldist x_merged x_local ≤ Δ`. -/
structure SpeculativeStep (X : Type*) [LawverePoset X] (Δ : ℝ) where
  x_local : X
  x_merged : X
  grow_only : x_local ≤ x_merged
  mass_budget : ldist x_merged x_local ≤ Δ

/-- Multi-hop grow-only trace of `n` concurrent unmerged updates whose individual `ldist`
increments sum to at most `Δ` automatically yields a valid `SpeculativeStep X Δ` via
directed triangle-inequality subadditivity. -/
theorem chain_mass_le {n : ℕ} (s : Fin (n + 1) → X)
    (hstep : ∀ i : Fin n, s i.castSucc ≤ s i.succ) :
    s 0 ≤ s (Fin.last n) ∧
      ldist (s (Fin.last n)) (s 0) ≤
        ∑ i : Fin n, ldist (s i.succ) (s i.castSucc) := by
  induction n with
  | zero =>
    simp [ldist_self]
  | succ k ih =>
    have hstep' : ∀ i : Fin k, s i.castSucc.castSucc ≤ s i.succ.castSucc :=
      fun i => by simpa [Fin.castSucc_succ] using hstep i.castSucc
    obtain ⟨hle_k, hdist_k⟩ := ih (fun i => s i.castSucc) hstep'
    have h0_eq : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    rw [h0_eq] at hle_k hdist_k
    have hlast_step : s (Fin.last k).castSucc ≤ s (Fin.last (k + 1)) := by
      simpa using hstep (Fin.last k)
    refine ⟨le_trans hle_k hlast_step, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hsum_eq :
        ∑ i : Fin k, ldist (s i.succ.castSucc) (s i.castSucc.castSucc) =
          ∑ i : Fin k, ldist (s i.castSucc.succ) (s i.castSucc.castSucc) := by
      congr 1
    rw [hsum_eq] at hdist_k
    have htri := ldist_triangle (s (Fin.last (k + 1))) (s (Fin.last k).castSucc) (s 0)
    have hlast_eq :
        ldist (s (Fin.last (k + 1))) (s (Fin.last k).castSucc) =
          ldist (s (Fin.last k).succ) (s (Fin.last k).castSucc) := rfl
    linarith

/-- Speculative retraction incurred by query `Q` on a `SpeculativeStep`. -/
def stepRetraction (Q : X → Y) {Δ : ℝ} (st : SpeculativeStep X Δ) : ℝ :=
  ldist (Q st.x_local) (Q st.x_merged)

/-- **Main Theorem 2(a) (Scale-Aware Upper Bound).**
Under barrier frequency `f_coord > 0` and aggregate update rate `r ≥ 0` with unmerged
mass window `Δ = r / f_coord`, every valid speculative execution obeys
  `stepRetraction Q st ≤ κ_Δ(Q) * (r / f_coord)`. -/
theorem speculative_retraction_le_scale
    {Q : X → Y} {r f_coord : ℝ} (hr : 0 < r) (hf : 0 < f_coord)
    (hfin : HasFiniteScaleRetraction Q (r / f_coord))
    (st : SpeculativeStep X (r / f_coord)) :
    stepRetraction Q st ≤ scaleRetractionModulus Q (r / f_coord) * (r / f_coord) := by
  have hΔ : 0 < r / f_coord := div_pos hr hf
  exact (scaleRetractionModulus_isBound hΔ hfin).2 st.x_local st.x_merged
    st.grow_only st.mass_budget

/-- **Main Theorem 2(a') (Global-Modulus Upper Bound).**
If `Q` has finite global retraction modulus `κ(Q)`, then
  `stepRetraction Q st ≤ κ_Δ(Q) * (r / f_coord) ≤ κ(Q) * (r / f_coord)`. -/
theorem speculative_retraction_le_global
    {Q : X → Y} {r f_coord : ℝ} (hr : 0 < r) (hf : 0 < f_coord)
    (hfin : HasFiniteRetraction Q)
    (st : SpeculativeStep X (r / f_coord)) :
    stepRetraction Q st ≤ retractionModulus Q * (r / f_coord) := by
  have hΔ : 0 < r / f_coord := div_pos hr hf
  have hsc : HasFiniteScaleRetraction Q (r / f_coord) :=
    ⟨retractionModulus Q, (retractionModulus_isBound hfin).toScaleBound⟩
  calc
    stepRetraction Q st
        ≤ scaleRetractionModulus Q (r / f_coord) * (r / f_coord) :=
          speculative_retraction_le_scale hr hf hsc st
    _ ≤ retractionModulus Q * (r / f_coord) :=
          mul_le_mul_of_nonneg_right
            (scaleRetractionModulus_le_retractionModulus hΔ hfin) (le_of_lt hΔ)

/-- **Main Theorem 2(b) (Tight Adversarial Two-Partition Lower Bound).**
For any strictly sub-extremal threshold `η < κ_Δ(Q) * (r / f_coord)` (with `0 < κ_Δ(Q)`),
there exists a valid two-partition concurrent execution `st : SpeculativeStep X (r / f_coord)`
whose speculative retraction strictly exceeds `η`. -/
theorem adversarial_two_partition_lower_bound
    {Q : X → Y} {r f_coord η : ℝ} (hr : 0 < r) (hf : 0 < f_coord)
    (hpos : 0 < scaleRetractionModulus Q (r / f_coord))
    (hη : η < scaleRetractionModulus Q (r / f_coord) * (r / f_coord)) :
    ∃ st : SpeculativeStep X (r / f_coord), η < stepRetraction Q st := by
  set Δ := r / f_coord with hΔ_def
  have hΔ : 0 < Δ := div_pos hr hf
  have hη_div : η / Δ < scaleRetractionModulus Q Δ := (div_lt_iff₀ hΔ).2 hη
  have hmax : max 0 (η / Δ) < scaleRetractionModulus Q Δ := max_lt hpos hη_div
  -- By definition of sSup, there is an element of scaleRetractionRatioSet Q Δ strictly > max 0 (η / Δ)
  rcases exists_lt_of_lt_csSup (scaleRetractionRatioSet_nonempty Q Δ) hmax with
    ⟨q, hq_mem, hq_gt⟩
  rcases hq_mem with rfl | ⟨x, x', hle, hdle, rfl⟩
  · -- Impossible: 0 cannot be strictly greater than max 0 (η / Δ) ≥ 0
    exact absurd hq_gt (not_lt.2 (le_max_left 0 (η / Δ)))
  · refine ⟨⟨x, x', hle, hdle⟩, ?_⟩
    have hgt : η / Δ < ldist (Q x) (Q x') / Δ := lt_of_le_of_lt (le_max_right 0 (η / Δ)) hq_gt
    exact (div_lt_div_iff_of_pos_right hΔ).1 hgt

/-- **Main Theorem 2(c) (Quantitative Lawvere–CALM Uncertainty Product).**
If a distributed execution protocol at barrier frequency `f_coord > 0` and aggregate update
rate `r > 0` guarantees worst-case speculative retraction `≤ ε` across all valid
two-partition concurrent schedules (`Δ = r / f_coord`), then
  `ε * f_coord ≥ κ_Δ(Q) * r`. -/
theorem uncertainty_product_lower_bound
    {Q : X → Y} {r f_coord ε : ℝ} (hr : 0 < r) (hf : 0 < f_coord)
    (hε_nonneg : 0 ≤ ε)
    (hguar : ∀ st : SpeculativeStep X (r / f_coord), stepRetraction Q st ≤ ε) :
    scaleRetractionModulus Q (r / f_coord) * r ≤ ε * f_coord := by
  have hΔ : 0 < r / f_coord := div_pos hr hf
  by_cases h0 : scaleRetractionModulus Q (r / f_coord) ≤ 0
  · have h1 : scaleRetractionModulus Q (r / f_coord) * r ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h0 (le_of_lt hr)
    have h2 : 0 ≤ ε * f_coord := mul_nonneg hε_nonneg (le_of_lt hf)
    exact le_trans h1 h2
  · push Not at h0
    by_contra hlt
    push Not at hlt
    have hη : ε < scaleRetractionModulus Q (r / f_coord) * (r / f_coord) := by
      have := (div_lt_div_iff_of_pos_right hf).2 hlt
      simpa [mul_div_assoc, mul_div_cancel_right₀ ε (ne_of_gt hf)] using this
    obtain ⟨st, hst⟩ := adversarial_two_partition_lower_bound hr hf h0 hη
    exact not_lt_of_ge (hguar st) hst

/-- Equivalent minimum coordination-frequency floor: `κ_Δ(Q) * r / ε ≤ f_coord`. -/
theorem coordination_frequency_lower_bound
    {Q : X → Y} {r f_coord ε : ℝ} (hr : 0 < r) (hf : 0 < f_coord) (hε : 0 < ε)
    (hguar : ∀ st : SpeculativeStep X (r / f_coord), stepRetraction Q st ≤ ε) :
    scaleRetractionModulus Q (r / f_coord) * r / ε ≤ f_coord := by
  have hprod := uncertainty_product_lower_bound hr hf (le_of_lt hε) hguar
  rw [div_le_iff₀ hε]
  linarith

/-- **Corollary (Boolean CALM Recovery).**
If `Q` is monotone (`κ(Q) = 0`), then speculative retraction is identically `0` for EVERY
unmerged concurrent mass budget `Δ` (even arbitrarily large `Δ` / zero coordination). -/
theorem boolean_calm_zero_retraction
    {Q : X → Y} (hmono : Monotone Q) {Δ : ℝ} (st : SpeculativeStep X Δ) :
    stepRetraction Q st = 0 :=
  ldist_eq_zero_of_le (hmono st.grow_only)

/-- Conversely, if `Q` is NOT monotone, there exists an unmerged pair witnessing strictly
positive retraction (coordination impossibility without barriers). -/
theorem boolean_calm_nonmonotone_obstruction
    {Q : X → Y} (hnot : ¬ Monotone Q) :
    ∃ (Δ : ℝ) (st : SpeculativeStep X Δ), 0 < stepRetraction Q st := by
  simp only [Monotone, not_forall] at hnot
  rcases hnot with ⟨x, x', hle, hnotle⟩
  refine ⟨ldist x' x, ⟨x, x', hle, le_rfl⟩, ldist_pos_of_not_le hnotle⟩

/-- **Scale-Invariance Under Positive Homogeneity.**
If `X` and `Y` admit positive scalar actions scaling `≤` and `ldist` linearly and `Q` is
positively homogeneous, then `κ_Δ(Q) = κ(Q)` identically for every `Δ > 0`. -/
theorem positive_homogeneous_scale_invariance
    (smulX : ℝ → X → X) (smulY : ℝ → Y → Y)
    (hX_le : ∀ {c : ℝ}, 0 < c → ∀ {a b : X}, a ≤ b → smulX c a ≤ smulX c b)
    (hX_dist : ∀ {c : ℝ}, 0 < c → ∀ a b : X, ldist (smulX c a) (smulX c b) = c * ldist a b)
    (hY_dist : ∀ {c : ℝ}, 0 < c → ∀ a b : Y, ldist (smulY c a) (smulY c b) = c * ldist a b)
    {Q : X → Y} (hQ_hom : ∀ {c : ℝ}, 0 < c → ∀ x : X, Q (smulX c x) = smulY c (Q x))
    (hfin : HasFiniteRetraction Q) {Δ : ℝ} (hΔ : 0 < Δ) :
    scaleRetractionModulus Q Δ = retractionModulus Q := by
  apply le_antisymm
  · exact scaleRetractionModulus_le_retractionModulus hΔ hfin
  · refine csSup_le (retractionRatioSet_nonempty Q) ?_
    rintro q (rfl | ⟨x, x', hle, hpos, rfl⟩)
    · exact scaleRetractionModulus_nonneg hΔ
        ⟨retractionModulus Q, (retractionModulus_isBound hfin).toScaleBound⟩
    · set c := Δ / ldist x' x with hc_def
      have hc : 0 < c := div_pos hΔ hpos
      have hle' : smulX c x ≤ smulX c x' := hX_le hc hle
      have hdist' : ldist (smulX c x') (smulX c x) = Δ := by
        rw [hX_dist hc, hc_def, div_mul_cancel₀ Δ (ne_of_gt hpos)]
      have hq_dist : ldist (Q (smulX c x)) (Q (smulX c x')) / Δ =
          ldist (Q x) (Q x') / ldist x' x := by
        rw [hQ_hom hc, hQ_hom hc, hY_dist hc, hc_def]
        field_simp [ne_of_gt hΔ, ne_of_gt hpos]
      have hmem : ldist (Q (smulX c x)) (Q (smulX c x')) / Δ ∈ scaleRetractionRatioSet Q Δ :=
        Or.inr ⟨smulX c x, smulX c x', hle', le_of_eq hdist', rfl⟩
      rw [← hq_dist]
      exact le_csSup
        (scaleRetractionRatioSet_bddAbove hΔ (retractionModulus_isBound hfin).toScaleBound)
        hmem

end CoordinationModel

end LawvereCalm
