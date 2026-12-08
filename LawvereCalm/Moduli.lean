import LawvereCalm.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Directed Sensitivity Moduli for Distributed Queries

Given `LawverePoset`s `X` and `Y` and a query `Q : X → Y`, we define:
- `IsForwardBound Q L`: `0 ≤ L` and `ldist (Q x') (Q x) ≤ L * ldist x' x` for all `x ≤ x'`.
- `IsRetractionBound Q κ`: `0 ≤ κ` and `ldist (Q x) (Q x') ≤ κ * ldist x' x` for all `x ≤ x'`.
- `forwardModulus Q` (`L_+(Q)`): the tightest forward expansion modulus (`sSup` of ratios).
- `retractionModulus Q` (`κ(Q)`): the tightest retraction modulus (`sSup` of ratios).
- `scaleRetractionModulus Q Δ` (`κ_Δ(Q)`): the scale-`Δ` retraction modulus controlling
  worst-case retraction over concurrent unmerged `ldist`-mass `≤ Δ`.

We prove exact optimality of the suprema, Boolean CALM recovery
(`retractionModulus Q = 0 ↔ Monotone Q` for finite-retraction queries), antitone
recovery (`forwardModulus Q = 0 ↔ Antitone Q`), and scale dominance `κ_Δ(Q) ≤ κ(Q)`.
-/

namespace LawvereCalm

section ModuliDefs

variable {X Y : Type*} [LawverePoset X] [LawverePoset Y]

/-- Certificate that `L ≥ 0` bounds forward expansion of `Q` along monotone state growth. -/
def IsForwardBound (Q : X → Y) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x x' : X, x ≤ x' → ldist (Q x') (Q x) ≤ L * ldist x' x

/-- Certificate that `κ ≥ 0` bounds retraction of `Q` along monotone state growth. -/
def IsRetractionBound (Q : X → Y) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∀ x x' : X, x ≤ x' → ldist (Q x) (Q x') ≤ κ * ldist x' x

/-- `Q` admits a finite global forward expansion modulus. -/
def HasFiniteForward (Q : X → Y) : Prop :=
  ∃ L : ℝ, IsForwardBound Q L

/-- `Q` admits a finite global retraction modulus. -/
def HasFiniteRetraction (Q : X → Y) : Prop :=
  ∃ κ : ℝ, IsRetractionBound Q κ

/-- Certificate that `B ≥ 0` bounds retraction of `Q` at scale `Δ > 0`. -/
def IsScaleRetractionBound (Q : X → Y) (Δ B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ x x' : X, x ≤ x' → ldist x' x ≤ Δ → ldist (Q x) (Q x') ≤ B * Δ

/-- `Q` admits a finite retraction bound at scale `Δ`. -/
def HasFiniteScaleRetraction (Q : X → Y) (Δ : ℝ) : Prop :=
  ∃ B : ℝ, IsScaleRetractionBound Q Δ B

/-- Set of forward expansion ratios (augmented with `0` to ensure nonemptiness). -/
def forwardRatioSet (Q : X → Y) : Set ℝ :=
  {0} ∪ { r : ℝ | ∃ x x' : X, x ≤ x' ∧ 0 < ldist x' x ∧ r = ldist (Q x') (Q x) / ldist x' x }

/-- Set of retraction ratios (augmented with `0` to ensure nonemptiness). -/
def retractionRatioSet (Q : X → Y) : Set ℝ :=
  {0} ∪ { r : ℝ | ∃ x x' : X, x ≤ x' ∧ 0 < ldist x' x ∧ r = ldist (Q x) (Q x') / ldist x' x }

/-- Set of scale-`Δ` retraction ratios (augmented with `0` to ensure nonemptiness). -/
def scaleRetractionRatioSet (Q : X → Y) (Δ : ℝ) : Set ℝ :=
  {0} ∪ { r : ℝ | ∃ x x' : X, x ≤ x' ∧ ldist x' x ≤ Δ ∧ r = ldist (Q x) (Q x') / Δ }

/-- Exact global forward expansion modulus `L_+(Q)`. -/
noncomputable def forwardModulus (Q : X → Y) : ℝ :=
  sSup (forwardRatioSet Q)

/-- Exact global retraction modulus `κ(Q)`. -/
noncomputable def retractionModulus (Q : X → Y) : ℝ :=
  sSup (retractionRatioSet Q)

/-- Exact scale-`Δ` retraction modulus `κ_Δ(Q)`. -/
noncomputable def scaleRetractionModulus (Q : X → Y) (Δ : ℝ) : ℝ :=
  sSup (scaleRetractionRatioSet Q Δ)

end ModuliDefs

section ModuliProperties

variable {X Y : Type*} [LawverePoset X] [LawverePoset Y]

theorem forwardRatioSet_nonempty (Q : X → Y) : (forwardRatioSet Q).Nonempty :=
  ⟨0, Or.inl rfl⟩

theorem retractionRatioSet_nonempty (Q : X → Y) : (retractionRatioSet Q).Nonempty :=
  ⟨0, Or.inl rfl⟩

theorem scaleRetractionRatioSet_nonempty (Q : X → Y) (Δ : ℝ) :
    (scaleRetractionRatioSet Q Δ).Nonempty :=
  ⟨0, Or.inl rfl⟩

theorem forwardRatioSet_bddAbove {Q : X → Y} {L : ℝ} (hL : IsForwardBound Q L) :
    BddAbove (forwardRatioSet Q) := by
  refine ⟨L, ?_⟩
  rintro r (rfl | ⟨x, x', hle, hpos, rfl⟩)
  · exact hL.1
  · exact (div_le_iff₀ hpos).2 (hL.2 x x' hle)

theorem retractionRatioSet_bddAbove {Q : X → Y} {κ : ℝ} (hκ : IsRetractionBound Q κ) :
    BddAbove (retractionRatioSet Q) := by
  refine ⟨κ, ?_⟩
  rintro r (rfl | ⟨x, x', hle, hpos, rfl⟩)
  · exact hκ.1
  · exact (div_le_iff₀ hpos).2 (hκ.2 x x' hle)

theorem scaleRetractionRatioSet_bddAbove {Q : X → Y} {Δ B : ℝ} (hΔ : 0 < Δ)
    (hB : IsScaleRetractionBound Q Δ B) : BddAbove (scaleRetractionRatioSet Q Δ) := by
  refine ⟨B, ?_⟩
  rintro r (rfl | ⟨x, x', hle, hdle, rfl⟩)
  · exact hB.1
  · exact (div_le_iff₀ hΔ).2 (hB.2 x x' hle hdle)

theorem forwardModulus_nonneg {Q : X → Y} (hfin : HasFiniteForward Q) :
    0 ≤ forwardModulus Q := by
  rcases hfin with ⟨L, hL⟩
  exact le_csSup (forwardRatioSet_bddAbove hL) (Or.inl rfl)

theorem retractionModulus_nonneg {Q : X → Y} (hfin : HasFiniteRetraction Q) :
    0 ≤ retractionModulus Q := by
  rcases hfin with ⟨κ, hκ⟩
  exact le_csSup (retractionRatioSet_bddAbove hκ) (Or.inl rfl)

theorem scaleRetractionModulus_nonneg {Q : X → Y} {Δ : ℝ} (hΔ : 0 < Δ)
    (hfin : HasFiniteScaleRetraction Q Δ) : 0 ≤ scaleRetractionModulus Q Δ := by
  rcases hfin with ⟨B, hB⟩
  exact le_csSup (scaleRetractionRatioSet_bddAbove hΔ hB) (Or.inl rfl)

theorem forwardModulus_le_of_isBound {Q : X → Y} {L : ℝ} (hL : IsForwardBound Q L) :
    forwardModulus Q ≤ L := by
  refine csSup_le (forwardRatioSet_nonempty Q) ?_
  rintro r (rfl | ⟨x, x', hle, hpos, rfl⟩)
  · exact hL.1
  · exact (div_le_iff₀ hpos).2 (hL.2 x x' hle)

theorem retractionModulus_le_of_isBound {Q : X → Y} {κ : ℝ} (hκ : IsRetractionBound Q κ) :
    retractionModulus Q ≤ κ := by
  refine csSup_le (retractionRatioSet_nonempty Q) ?_
  rintro r (rfl | ⟨x, x', hle, hpos, rfl⟩)
  · exact hκ.1
  · exact (div_le_iff₀ hpos).2 (hκ.2 x x' hle)

theorem scaleRetractionModulus_le_of_isBound {Q : X → Y} {Δ B : ℝ} (hΔ : 0 < Δ)
    (hB : IsScaleRetractionBound Q Δ B) : scaleRetractionModulus Q Δ ≤ B := by
  refine csSup_le (scaleRetractionRatioSet_nonempty Q Δ) ?_
  rintro r (rfl | ⟨x, x', hle, hdle, rfl⟩)
  · exact hB.1
  · exact (div_le_iff₀ hΔ).2 (hB.2 x x' hle hdle)

/-- For any finite-forward query, `forwardModulus Q` is itself a valid forward bound. -/
theorem forwardModulus_isBound {Q : X → Y} (hfin : HasFiniteForward Q) :
    IsForwardBound Q (forwardModulus Q) := by
  rcases hfin with ⟨L, hL⟩
  refine ⟨forwardModulus_nonneg ⟨L, hL⟩, ?_⟩
  intro x x' hle
  by_cases h0 : ldist x' x = 0
  · have hxeq : x = x' := le_antisymm hle (le_of_ldist_eq_zero h0)
    subst hxeq
    simp [ldist_self]
  · have hpos : 0 < ldist x' x := lt_of_le_of_ne (ldist_nonneg x' x) (Ne.symm h0)
    have hmem : ldist (Q x') (Q x) / ldist x' x ∈ forwardRatioSet Q :=
      Or.inr ⟨x, x', hle, hpos, rfl⟩
    have hle_sup := le_csSup (forwardRatioSet_bddAbove hL) hmem
    exact (div_le_iff₀ hpos).1 hle_sup

/-- For any finite-retraction query, `retractionModulus Q` is itself a valid retraction bound. -/
theorem retractionModulus_isBound {Q : X → Y} (hfin : HasFiniteRetraction Q) :
    IsRetractionBound Q (retractionModulus Q) := by
  rcases hfin with ⟨κ, hκ⟩
  refine ⟨retractionModulus_nonneg ⟨κ, hκ⟩, ?_⟩
  intro x x' hle
  by_cases h0 : ldist x' x = 0
  · have hxeq : x = x' := le_antisymm hle (le_of_ldist_eq_zero h0)
    subst hxeq
    simp [ldist_self]
  · have hpos : 0 < ldist x' x := lt_of_le_of_ne (ldist_nonneg x' x) (Ne.symm h0)
    have hmem : ldist (Q x) (Q x') / ldist x' x ∈ retractionRatioSet Q :=
      Or.inr ⟨x, x', hle, hpos, rfl⟩
    have hle_sup := le_csSup (retractionRatioSet_bddAbove hκ) hmem
    exact (div_le_iff₀ hpos).1 hle_sup

/-- For any scale-`Δ`-bounded query, `scaleRetractionModulus Q Δ` is itself a valid bound. -/
theorem scaleRetractionModulus_isBound {Q : X → Y} {Δ : ℝ} (hΔ : 0 < Δ)
    (hfin : HasFiniteScaleRetraction Q Δ) :
    IsScaleRetractionBound Q Δ (scaleRetractionModulus Q Δ) := by
  rcases hfin with ⟨B, hB⟩
  refine ⟨scaleRetractionModulus_nonneg hΔ ⟨B, hB⟩, ?_⟩
  intro x x' hle hdle
  have hmem : ldist (Q x) (Q x') / Δ ∈ scaleRetractionRatioSet Q Δ :=
    Or.inr ⟨x, x', hle, hdle, rfl⟩
  have hle_sup := le_csSup (scaleRetractionRatioSet_bddAbove hΔ hB) hmem
  exact (div_le_iff₀ hΔ).1 hle_sup

/-- Any global retraction bound `κ` induces a scale-`Δ` bound of at most `κ`. -/
theorem IsRetractionBound.toScaleBound {Q : X → Y} {κ Δ : ℝ} (hκ : IsRetractionBound Q κ) :
    IsScaleRetractionBound Q Δ κ := by
  refine ⟨hκ.1, ?_⟩
  intro x x' hle hdle
  calc
    ldist (Q x) (Q x') ≤ κ * ldist x' x := hκ.2 x x' hle
    _ ≤ κ * Δ := mul_le_mul_of_nonneg_left hdle hκ.1

/-- Scale-`Δ` retraction modulus never exceeds the global retraction modulus: `κ_Δ(Q) ≤ κ(Q)`. -/
theorem scaleRetractionModulus_le_retractionModulus {Q : X → Y} {Δ : ℝ} (hΔ : 0 < Δ)
    (hfin : HasFiniteRetraction Q) :
    scaleRetractionModulus Q Δ ≤ retractionModulus Q :=
  scaleRetractionModulus_le_of_isBound hΔ (retractionModulus_isBound hfin).toScaleBound

/-- Boolean CALM recovery (monotone queries have zero retraction modulus). -/
theorem isRetractionBound_zero_iff_monotone (Q : X → Y) :
    IsRetractionBound Q 0 ↔ Monotone Q := by
  constructor
  · intro h x x' hle
    have h0 := h.2 x x' hle
    rw [zero_mul] at h0
    exact le_of_ldist_le_zero h0
  · intro hmono
    refine ⟨le_rfl, ?_⟩
    intro x x' hle
    rw [zero_mul, ldist_eq_zero_of_le (hmono hle)]

theorem retractionModulus_eq_zero_of_monotone {Q : X → Y} (hmono : Monotone Q) :
    retractionModulus Q = 0 := by
  have hb : IsRetractionBound Q 0 := (isRetractionBound_zero_iff_monotone Q).2 hmono
  exact le_antisymm (retractionModulus_le_of_isBound hb) (retractionModulus_nonneg ⟨0, hb⟩)

theorem monotone_iff_retractionModulus_eq_zero {Q : X → Y} (hfin : HasFiniteRetraction Q) :
    Monotone Q ↔ retractionModulus Q = 0 := by
  constructor
  · exact retractionModulus_eq_zero_of_monotone
  · intro h0
    have hb := retractionModulus_isBound hfin
    rw [h0] at hb
    exact (isRetractionBound_zero_iff_monotone Q).1 hb

/-- Dual antitone recovery (`L_+(Q) = 0 ↔ Antitone Q`). -/
theorem isForwardBound_zero_iff_antitone (Q : X → Y) :
    IsForwardBound Q 0 ↔ Antitone Q := by
  constructor
  · intro h x x' hle
    have h0 := h.2 x x' hle
    rw [zero_mul] at h0
    exact le_of_ldist_le_zero h0
  · intro hanti
    refine ⟨le_rfl, ?_⟩
    intro x x' hle
    rw [zero_mul, ldist_eq_zero_of_le (hanti hle)]

theorem forwardModulus_eq_zero_of_antitone {Q : X → Y} (hanti : Antitone Q) :
    forwardModulus Q = 0 := by
  have hb : IsForwardBound Q 0 := (isForwardBound_zero_iff_antitone Q).2 hanti
  exact le_antisymm (forwardModulus_le_of_isBound hb) (forwardModulus_nonneg ⟨0, hb⟩)

theorem antitone_iff_forwardModulus_eq_zero {Q : X → Y} (hfin : HasFiniteForward Q) :
    Antitone Q ↔ forwardModulus Q = 0 := by
  constructor
  · exact forwardModulus_eq_zero_of_antitone
  · intro h0
    have hb := forwardModulus_isBound hfin
    rw [h0] at hb
    exact (isForwardBound_zero_iff_antitone Q).1 hb

/-- Identity query has `L_+(id) ≤ 1` and `κ(id) = 0`. -/
theorem id_isForwardBound : IsForwardBound (id : X → X) 1 :=
  ⟨zero_le_one, fun _ _ _ => by simp⟩

theorem id_isRetractionBound : IsRetractionBound (id : X → X) 0 :=
  (isRetractionBound_zero_iff_monotone id).2 monotone_id

end ModuliProperties

end LawvereCalm
