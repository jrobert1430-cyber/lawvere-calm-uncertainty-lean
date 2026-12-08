import LawvereCalm.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Canonical Meet-Splitting and Join-Splitting Lawvere Posets

We verify that the standard distributed-systems and logical state spaces are
`LawverePoset`s satisfying BOTH `MeetSplitting` and `JoinSplitting` (hence
`InterpSplitting`), so the `2×2` Monus-Retraction Matrix Calculus applies to them
unconditionally:

1. `ℝ≥0` (`NNReal`) with residuated monus `d(a, b) = max 0 (a - b)`.
2. `Fin d → ℝ≥0` (wrapped as `L1MonusVec d`) with `ℓ₁`-monus `∑ i, max 0 (a i - b i)`.
3. `Fin d → ℝ≥0` (wrapped as `LInfMonusVec d`) with `ℓ_∞`-monus `sup_i max 0 (a i - b i)`.
4. `ℕ` with truncated subtraction `((a - b : ℕ) : ℝ)`.
5. Bounded Łukasiewicz/MV chain `LukasiewiczUnit` (`[0, 1]`) with `max 0 (a - b)`.
-/

namespace LawvereCalm

/-! ### 1. Nonnegative Reals `ℝ≥0` with Monus Metric -/

/-- `NNReal` with directed monus `d(a, b) = max 0 ((a : ℝ) - (b : ℝ))`. -/
instance : LawverePoset NNReal where
  ldist a b := max 0 ((a : ℝ) - (b : ℝ))
  ldist_nonneg _ _ := le_max_left 0 _
  ldist_eq_zero_iff a b := by
    constructor
    · intro h
      have hle : (a : ℝ) - (b : ℝ) ≤ 0 := by
        have := le_max_right 0 ((a : ℝ) - (b : ℝ))
        linarith
      exact NNReal.coe_le_coe.1 (by linarith)
    · intro h
      have hle : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.2 h
      exact max_eq_left (by linarith)
  ldist_triangle a b c := by
    simp only [max_le_iff]
    constructor
    · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    · have h1 : (a : ℝ) - (b : ℝ) ≤ max 0 ((a : ℝ) - (b : ℝ)) := le_max_right _ _
      have h2 : (b : ℝ) - (c : ℝ) ≤ max 0 ((b : ℝ) - (c : ℝ)) := le_max_right _ _
      linarith

instance : MeetSplitting NNReal where
  ldist_inf_right_le a b := by
    change max 0 ((a : ℝ) - ((a ⊓ b : NNReal) : ℝ)) ≤ max 0 ((a : ℝ) - (b : ℝ))
    rw [NNReal.coe_min]
    rcases le_total (a : ℝ) (b : ℝ) with hab | hba
    · rw [min_eq_left hab, sub_self, max_self]
      exact le_max_left _ _
    · rw [min_eq_right hba]

instance : JoinSplitting NNReal where
  ldist_sup_left_le a b := by
    change max 0 (((a ⊔ b : NNReal) : ℝ) - (a : ℝ)) ≤ max 0 ((b : ℝ) - (a : ℝ))
    rw [NNReal.coe_max]
    rcases le_total (a : ℝ) (b : ℝ) with hab | hba
    · rw [max_eq_right hab]
    · rw [max_eq_left hba, sub_self, max_self]
      exact le_max_left _ _

/-! ### 2. `L1MonusVec d`: `ℝ₊^d` with `ℓ₁`-Monus Metric -/

/-- Wrapper for `Fin d → NNReal` equipped with the `ℓ₁`-monus Lawvere metric. -/
structure L1MonusVec (d : ℕ) where
  coords : Fin d → NNReal

namespace L1MonusVec

@[ext]
theorem ext {d : ℕ} {x y : L1MonusVec d} (h : ∀ i, x.coords i = y.coords i) : x = y := by
  cases x; cases y; congr; funext i; exact h i

instance (d : ℕ) : Lattice (L1MonusVec d) where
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

instance (d : ℕ) : LawverePoset (L1MonusVec d) where
  ldist x y := ∑ i : Fin d, ldist (x.coords i) (y.coords i)
  ldist_nonneg x y := Finset.sum_nonneg fun i _ => ldist_nonneg (x.coords i) (y.coords i)
  ldist_eq_zero_iff x y := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ldist_nonneg (x.coords i) (y.coords i))]
    constructor
    · intro h i
      exact (ldist_eq_zero_iff _ _).1 (h i (Finset.mem_univ i))
    · intro h i _
      exact (ldist_eq_zero_iff _ _).2 (h i)
  ldist_triangle x y z := by
    calc ∑ i : Fin d, ldist (x.coords i) (z.coords i)
        ≤ ∑ i : Fin d, (ldist (x.coords i) (y.coords i) + ldist (y.coords i) (z.coords i)) :=
          Finset.sum_le_sum fun i _ => ldist_triangle (x.coords i) (y.coords i) (z.coords i)
      _ = (∑ i : Fin d, ldist (x.coords i) (y.coords i)) +
            ∑ i : Fin d, ldist (y.coords i) (z.coords i) := Finset.sum_add_distrib

instance (d : ℕ) : MeetSplitting (L1MonusVec d) where
  ldist_inf_right_le x y := by
    change (∑ i : Fin d, ldist (x.coords i) (x.coords i ⊓ y.coords i)) ≤
      ∑ i : Fin d, ldist (x.coords i) (y.coords i)
    exact Finset.sum_le_sum fun i _ => MeetSplitting.ldist_inf_right_le (x.coords i) (y.coords i)

instance (d : ℕ) : JoinSplitting (L1MonusVec d) where
  ldist_sup_left_le x y := by
    change (∑ i : Fin d, ldist (x.coords i ⊔ y.coords i) (x.coords i)) ≤
      ∑ i : Fin d, ldist (y.coords i) (x.coords i)
    exact Finset.sum_le_sum fun i _ => JoinSplitting.ldist_sup_left_le (x.coords i) (y.coords i)

end L1MonusVec

/-! ### 3. `LInfMonusVec d`: `ℝ₊^d` with `ℓ_∞`-Monus Metric -/

/-- Wrapper for `Fin d → NNReal` equipped with the `ℓ_∞`-monus Lawvere metric. -/
structure LInfMonusVec (d : ℕ) where
  coords : Fin d → NNReal

namespace LInfMonusVec

@[ext]
theorem ext {d : ℕ} {x y : LInfMonusVec d} (h : ∀ i, x.coords i = y.coords i) : x = y := by
  cases x; cases y; congr; funext i; exact h i

instance (d : ℕ) : Lattice (LInfMonusVec d) where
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

/-- Coordinatewise supremum of directed monus distances (0 when `d = 0`). -/
def supDist {d : ℕ} (x y : LInfMonusVec d) : ℝ :=
  (Finset.univ : Finset (Option (Fin d))).sup' (Finset.univ_nonempty)
    (fun o : Option (Fin d) => match o with
      | none => (0 : ℝ)
      | some i => ldist (x.coords i) (y.coords i))

theorem supDist_nonneg {d : ℕ} (x y : LInfMonusVec d) : 0 ≤ supDist x y :=
  Finset.le_sup' (f := fun o : Option (Fin d) => match o with
    | none => (0 : ℝ)
    | some i => ldist (x.coords i) (y.coords i)) (Finset.mem_univ none)

theorem le_supDist {d : ℕ} (x y : LInfMonusVec d) (i : Fin d) :
    ldist (x.coords i) (y.coords i) ≤ supDist x y :=
  Finset.le_sup' (f := fun o : Option (Fin d) => match o with
    | none => (0 : ℝ)
    | some j => ldist (x.coords j) (y.coords j)) (Finset.mem_univ (some i))

theorem supDist_le_iff {d : ℕ} (x y : LInfMonusVec d) {c : ℝ} :
    supDist x y ≤ c ↔ 0 ≤ c ∧ ∀ i : Fin d, ldist (x.coords i) (y.coords i) ≤ c := by
  unfold supDist
  rw [Finset.sup'_le_iff]
  constructor
  · intro h
    exact ⟨h none (Finset.mem_univ none), fun i => h (some i) (Finset.mem_univ (some i))⟩
  · rintro ⟨h0, hi⟩ o _
    cases o with
    | none => exact h0
    | some i => exact hi i

instance (d : ℕ) : LawverePoset (LInfMonusVec d) where
  ldist := supDist
  ldist_nonneg := supDist_nonneg
  ldist_eq_zero_iff x y := by
    constructor
    · intro h i
      have hle : ldist (x.coords i) (y.coords i) ≤ 0 := by
        rw [← h]; exact le_supDist x y i
      exact le_of_ldist_le_zero hle
    · intro h
      apply le_antisymm _ (supDist_nonneg x y)
      rw [supDist_le_iff]
      exact ⟨le_rfl, fun i => le_of_eq (ldist_eq_zero_of_le (h i))⟩
  ldist_triangle x y z := by
    rw [supDist_le_iff]
    refine ⟨add_nonneg (supDist_nonneg x y) (supDist_nonneg y z), fun i => ?_⟩
    exact le_trans (ldist_triangle (x.coords i) (y.coords i) (z.coords i))
      (add_le_add (le_supDist x y i) (le_supDist y z i))

instance (d : ℕ) : MeetSplitting (LInfMonusVec d) where
  ldist_inf_right_le x y := by
    change supDist x (x ⊓ y) ≤ supDist x y
    rw [supDist_le_iff]
    refine ⟨supDist_nonneg x y, fun i => ?_⟩
    exact le_trans (MeetSplitting.ldist_inf_right_le (x.coords i) (y.coords i))
      (le_supDist x y i)

instance (d : ℕ) : JoinSplitting (LInfMonusVec d) where
  ldist_sup_left_le x y := by
    change supDist (x ⊔ y) x ≤ supDist y x
    rw [supDist_le_iff]
    refine ⟨supDist_nonneg y x, fun i => ?_⟩
    exact le_trans (JoinSplitting.ldist_sup_left_le (x.coords i) (y.coords i))
      (le_supDist y x i)

end LInfMonusVec

/-! ### 4. Natural Numbers `ℕ` with Truncated Subtraction -/

instance : LawverePoset ℕ where
  ldist a b := ((a - b : ℕ) : ℝ)
  ldist_nonneg a b := Nat.cast_nonneg _
  ldist_eq_zero_iff a b := by
    rw [Nat.cast_eq_zero, Nat.sub_eq_zero_iff_le]
  ldist_triangle a b c := by
    have hnat : a - c ≤ (a - b) + (b - c) := by omega
    exact_mod_cast hnat

instance : MeetSplitting ℕ where
  ldist_inf_right_le a b := by
    change ((a - min a b : ℕ) : ℝ) ≤ ((a - b : ℕ) : ℝ)
    have hnat : a - min a b ≤ a - b := by omega
    exact_mod_cast hnat

instance : JoinSplitting ℕ where
  ldist_sup_left_le a b := by
    change ((max a b - a : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ)
    have hnat : max a b - a ≤ b - a := by omega
    exact_mod_cast hnat

/-! ### 5. Bounded Łukasiewicz / MV Chain `[0, 1]` -/

/-- The standard Łukasiewicz MV-algebra carrier `[0, 1] ⊂ ℝ`. -/
abbrev LukasiewiczUnit := Set.Icc (0 : ℝ) 1

instance : LawverePoset LukasiewiczUnit where
  ldist a b := max 0 ((a : ℝ) - (b : ℝ))
  ldist_nonneg _ _ := le_max_left 0 _
  ldist_eq_zero_iff a b := by
    constructor
    · intro h
      have hle : (a : ℝ) - (b : ℝ) ≤ 0 := by
        have := le_max_right 0 ((a : ℝ) - (b : ℝ))
        linarith
      exact Subtype.coe_le_coe.1 (by linarith)
    · intro h
      have hle : (a : ℝ) ≤ (b : ℝ) := Subtype.coe_le_coe.2 h
      exact max_eq_left (by linarith)
  ldist_triangle a b c := by
    simp only [max_le_iff]
    constructor
    · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    · have h1 : (a : ℝ) - (b : ℝ) ≤ max 0 ((a : ℝ) - (b : ℝ)) := le_max_right _ _
      have h2 : (b : ℝ) - (c : ℝ) ≤ max 0 ((b : ℝ) - (c : ℝ)) := le_max_right _ _
      linarith

instance : MeetSplitting LukasiewiczUnit where
  ldist_inf_right_le a b := by
    change max 0 ((a : ℝ) - min (a : ℝ) (b : ℝ)) ≤ max 0 ((a : ℝ) - (b : ℝ))
    rcases le_total (a : ℝ) (b : ℝ) with hab | hba
    · rw [min_eq_left hab, sub_self, max_self]; exact le_max_left _ _
    · rw [min_eq_right hba]

instance : JoinSplitting LukasiewiczUnit where
  ldist_sup_left_le a b := by
    change max 0 (max (a : ℝ) (b : ℝ) - (a : ℝ)) ≤ max 0 ((b : ℝ) - (a : ℝ))
    rcases le_total (a : ℝ) (b : ℝ) with hab | hba
    · rw [max_eq_right hab]
    · rw [max_eq_left hba, sub_self, max_self]; exact le_max_left _ _

end LawvereCalm
