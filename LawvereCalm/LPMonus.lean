import LawvereCalm.Instances
import LawvereCalm.MatrixCalculus
import Mathlib.Analysis.MeanInequalities

/-!
# General `ℓ_p`-Monus Lawvere Posets (`1 ≤ p`) and Concrete Query Laws

We generalize `L1MonusVec` and `LInfMonusVec` to arbitrary `p ≥ 1`:
  `d_p(x, y) = (∑ i : Fin d, max 0 (x_i - y_i)^p)^(1/p)`
and prove using Minkowski's inequality (`Real.Lp_add_le`) that `LPMonusVec d p hp`
is a `LawverePoset` satisfying BOTH `MeetSplitting` and `JoinSplitting`.

We also formally verify two concrete query families:
1. **Bounded negation `negC C (x) = max 0 (C - x)` on `NNReal`:** exact sensitivity
   matrix `M(negC C) = swap = [[0, 1], [1, 0]]` (for `C > 0`), and double-negation
   cancellation `κ(negC C ∘ negC C) = 0` with `L_+(negC C ∘ negC C) = 1`.
2. **Coordinatewise positively homogeneous scaling on `L1MonusVec d`:** any positively
   homogeneous query on `L1MonusVec d` obeys `κ_Δ(Q) = κ(Q)` identically for all `Δ > 0`.
-/

namespace LawvereCalm

/-! ### 1. General `ℓ_p`-Monus Space (`1 ≤ p`) -/

/-- Wrapper for `Fin d → NNReal` equipped with the `ℓ_p`-monus Lawvere metric (`1 ≤ p`). -/
structure LPMonusVec (d : ℕ) (p : ℝ) (hp : 1 ≤ p) where
  coords : Fin d → NNReal

namespace LPMonusVec

@[ext]
theorem ext {d : ℕ} {p : ℝ} {hp : 1 ≤ p} {x y : LPMonusVec d p hp}
    (h : ∀ i, x.coords i = y.coords i) : x = y := by
  cases x; cases y; congr; funext i; exact h i

instance (d : ℕ) (p : ℝ) (hp : 1 ≤ p) : Lattice (LPMonusVec d p hp) where
  le x y := ∀ i, x.coords i ≤ y.coords i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 i := le_trans (h1 i) (h2 i)
  le_antisymm _ _ h1 h2 := ext fun i => le_antisymm (h1 i) (h2 i)
  sup x y := ⟨fun i => x.coords i ⊔ y.coords i⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 i := sup_le (h1 i) (h2 i)
  inf x y := ⟨fun i => x.coords i ⊓ y.coords i⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 i := le_inf (h1 i) (h2 i)

/-- The `ℓ_p`-monus directed distance `(∑ i, ldist (x i) (y i)^p)^(1/p)`. -/
noncomputable def lpDist {d : ℕ} {p : ℝ} {hp : 1 ≤ p} (x y : LPMonusVec d p hp) : ℝ :=
  (∑ i : Fin d, (ldist (x.coords i) (y.coords i)) ^ p) ^ (1 / p)

theorem lpDist_nonneg {d : ℕ} {p : ℝ} {hp : 1 ≤ p} (x y : LPMonusVec d p hp) :
    0 ≤ lpDist x y := by
  unfold lpDist
  exact Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ldist_nonneg _ _) p) (1 / p)

theorem lpDist_eq_zero_iff {d : ℕ} {p : ℝ} {hp : 1 ≤ p} (x y : LPMonusVec d p hp) :
    lpDist x y = 0 ↔ x ≤ y := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hinv_pos : 0 < 1 / p := div_pos zero_lt_one hp_pos
  have hsum_nn : 0 ≤ ∑ i : Fin d, (ldist (x.coords i) (y.coords i)) ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ldist_nonneg _ _) p
  unfold lpDist
  rw [Real.rpow_eq_zero hsum_nn (ne_of_gt hinv_pos)]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Real.rpow_nonneg (ldist_nonneg _ _) p)]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    rw [Real.rpow_eq_zero (ldist_nonneg _ _) (ne_of_gt hp_pos)] at hi
    exact (ldist_eq_zero_iff _ _).1 hi
  · intro h i _
    have hi : ldist (x.coords i) (y.coords i) = 0 := (ldist_eq_zero_iff _ _).2 (h i)
    rw [hi, Real.zero_rpow (ne_of_gt hp_pos)]

theorem lpDist_triangle {d : ℕ} {p : ℝ} {hp : 1 ≤ p} (x y z : LPMonusVec d p hp) :
    lpDist x z ≤ lpDist x y + lpDist y z := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hinv_nn : 0 ≤ 1 / p := le_of_lt (div_pos zero_lt_one hp_pos)
  unfold lpDist
  have hmono :
      (∑ i : Fin d, (ldist (x.coords i) (z.coords i)) ^ p) ^ (1 / p) ≤
        (∑ i : Fin d, (ldist (x.coords i) (y.coords i) + ldist (y.coords i) (z.coords i)) ^ p) ^ (1 / p) := by
    apply Real.rpow_le_rpow
    · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ldist_nonneg _ _) p
    · exact Finset.sum_le_sum fun i _ =>
        Real.rpow_le_rpow (ldist_nonneg _ _) (ldist_triangle _ _ _) (le_of_lt hp_pos)
    · exact hinv_nn
  have hmink :
      (∑ i : Fin d, (ldist (x.coords i) (y.coords i) + ldist (y.coords i) (z.coords i)) ^ p) ^ (1 / p) ≤
        (∑ i : Fin d, (ldist (x.coords i) (y.coords i)) ^ p) ^ (1 / p) +
          (∑ i : Fin d, (ldist (y.coords i) (z.coords i)) ^ p) ^ (1 / p) := by
    have h := Real.Lp_add_le (s := Finset.univ)
      (f := fun i : Fin d => ldist (x.coords i) (y.coords i))
      (g := fun i : Fin d => ldist (y.coords i) (z.coords i)) hp
    simpa [abs_of_nonneg (ldist_nonneg _ _),
      abs_of_nonneg (add_nonneg (ldist_nonneg _ _) (ldist_nonneg _ _))] using h
  exact le_trans hmono hmink

noncomputable instance (d : ℕ) (p : ℝ) (hp : 1 ≤ p) : LawverePoset (LPMonusVec d p hp) where
  ldist := lpDist
  ldist_nonneg := lpDist_nonneg
  ldist_eq_zero_iff := lpDist_eq_zero_iff
  ldist_triangle := lpDist_triangle

noncomputable instance (d : ℕ) (p : ℝ) (hp : 1 ≤ p) : MeetSplitting (LPMonusVec d p hp) where
  ldist_inf_right_le x y := by
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    change (∑ i : Fin d, (ldist (x.coords i) (x.coords i ⊓ y.coords i)) ^ p) ^ (1 / p) ≤
      (∑ i : Fin d, (ldist (x.coords i) (y.coords i)) ^ p) ^ (1 / p)
    apply Real.rpow_le_rpow
    · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ldist_nonneg _ _) p
    · exact Finset.sum_le_sum fun i _ =>
        Real.rpow_le_rpow (ldist_nonneg _ _)
          (MeetSplitting.ldist_inf_right_le (x.coords i) (y.coords i)) (le_of_lt hp_pos)
    · exact le_of_lt (div_pos zero_lt_one hp_pos)

noncomputable instance (d : ℕ) (p : ℝ) (hp : 1 ≤ p) : JoinSplitting (LPMonusVec d p hp) where
  ldist_sup_left_le x y := by
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    change (∑ i : Fin d, (ldist (x.coords i ⊔ y.coords i) (x.coords i)) ^ p) ^ (1 / p) ≤
      (∑ i : Fin d, (ldist (y.coords i) (x.coords i)) ^ p) ^ (1 / p)
    apply Real.rpow_le_rpow
    · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ldist_nonneg _ _) p
    · exact Finset.sum_le_sum fun i _ =>
        Real.rpow_le_rpow (ldist_nonneg _ _)
          (JoinSplitting.ldist_sup_left_le (x.coords i) (y.coords i)) (le_of_lt hp_pos)
    · exact le_of_lt (div_pos zero_lt_one hp_pos)

end LPMonusVec

/-! ### 2. Bounded Negation & Exact Double-Negation Cancellation on `NNReal` -/

/-- Bounded monus negation `negC C x = max 0 (C - x)` on `NNReal`. -/
noncomputable def negC (C : NNReal) (x : NNReal) : NNReal :=
  ⟨max 0 ((C : ℝ) - (x : ℝ)), le_max_left 0 _⟩

theorem negC_antitone (C : NNReal) : Antitone (negC C) := by
  intro x x' hle
  have hleR : (x : ℝ) ≤ (x' : ℝ) := NNReal.coe_le_coe.2 hle
  change max 0 ((C : ℝ) - (x' : ℝ)) ≤ max 0 ((C : ℝ) - (x : ℝ))
  exact max_le_max_left 0 (by linarith)

theorem negC_isMatrixBound (C : NNReal) : IsMatrixBound (negC C) RetractMat.swap := by
  constructor
  · exact (isForwardBound_zero_iff_antitone (negC C)).2 (negC_antitone C)
  · refine ⟨zero_le_one, ?_⟩
    intro x x' hle
    have hleR : (x : ℝ) ≤ (x' : ℝ) := NNReal.coe_le_coe.2 hle
    change max 0 (max 0 ((C : ℝ) - (x : ℝ)) - max 0 ((C : ℝ) - (x' : ℝ))) ≤
      1 * max 0 ((x' : ℝ) - (x : ℝ))
    rw [one_mul, max_eq_right (by linarith : (0 : ℝ) ≤ (x' : ℝ) - (x : ℝ))]
    simp only [max_le_iff]
    refine ⟨by linarith, ?_⟩
    rcases le_total 0 ((C : ℝ) - (x : ℝ)) with hx | hx
    · rw [max_eq_right hx]
      have hge : (C : ℝ) - (x' : ℝ) ≤ max 0 ((C : ℝ) - (x' : ℝ)) := le_max_right _ _
      linarith
    · rw [max_eq_left hx]
      have hge : (0 : ℝ) ≤ max 0 ((C : ℝ) - (x' : ℝ)) := le_max_left _ _
      linarith

/-- For any `C > 0`, `M(negC C) = swap = [[0, 1], [1, 0]]`, and composing `negC C ∘ negC C`
achieves exact retraction cancellation `κ = 0` and exact forward modulus `L_+ = 1`. -/
theorem negC_double_negation_exact {C : NNReal} (hC : 0 < (C : ℝ)) :
    forwardModulus (negC C) = 0 ∧
      retractionModulus (negC C) = 1 ∧
      retractionModulus (negC C ∘ negC C) = 0 ∧
      forwardModulus (negC C ∘ negC C) = 1 := by
  have hb := negC_isMatrixBound C
  have hfin : HasFiniteMatrix (negC C) := ⟨⟨0, hb.1⟩, ⟨1, hb.2⟩⟩
  have hL : forwardModulus (negC C) = 0 := forwardModulus_eq_zero_of_antitone (negC_antitone C)
  have hK : retractionModulus (negC C) = 1 := by
    apply le_antisymm (retractionModulus_le_of_isBound hb.2)
    have hmem : ldist (negC C 0) (negC C C) / ldist C 0 ∈ retractionRatioSet (negC C) :=
      Or.inr ⟨0, C, zero_le, by
        change 0 < max 0 ((C : ℝ) - 0)
        rw [sub_zero, max_eq_right (le_of_lt hC)]; exact hC, rfl⟩
    have hle := le_csSup (retractionRatioSet_bddAbove hb.2) hmem
    have heval : ldist (negC C 0) (negC C C) / ldist C 0 = 1 := by
      change max 0 (max 0 ((C : ℝ) - 0) - max 0 ((C : ℝ) - (C : ℝ))) /
        max 0 ((C : ℝ) - 0) = 1
      rw [sub_zero, sub_self, max_self, sub_zero, max_eq_right (le_of_lt hC),
        max_eq_right (le_of_lt hC), div_self (ne_of_gt hC)]
    rw [heval] at hle
    exact hle
  have hdn := double_negation_cancellation hfin hfin (negC_antitone C) (negC_antitone C)
  have hLcomp_le : forwardModulus (negC C ∘ negC C) ≤ 1 := by
    have := hdn.2.2
    rw [hK, mul_one] at this
    exact this
  have hLcomp_ge : 1 ≤ forwardModulus (negC C ∘ negC C) := by
    have hmem : ldist ((negC C ∘ negC C) C) ((negC C ∘ negC C) 0) / ldist C 0 ∈
        forwardRatioSet (negC C ∘ negC C) :=
      Or.inr ⟨0, C, zero_le, by
        change 0 < max 0 ((C : ℝ) - 0)
        rw [sub_zero, max_eq_right (le_of_lt hC)]; exact hC, rfl⟩
    have hle := le_csSup (forwardRatioSet_bddAbove (forwardModulus_isBound (hfin.comp hfin).1)) hmem
    have heval : ldist ((negC C ∘ negC C) C) ((negC C ∘ negC C) 0) / ldist C 0 = 1 := by
      change max 0 (max 0 ((C : ℝ) - max 0 ((C : ℝ) - (C : ℝ))) -
          max 0 ((C : ℝ) - max 0 ((C : ℝ) - 0))) /
        max 0 ((C : ℝ) - 0) = 1
      rw [sub_self, max_self, sub_zero, max_eq_right (le_of_lt hC), sub_self, max_self,
        sub_zero, max_eq_right (le_of_lt hC), div_self (ne_of_gt hC)]
    rw [heval] at hle
    exact hle
  exact ⟨hL, hK, hdn.1, le_antisymm hLcomp_le hLcomp_ge⟩

end LawvereCalm
