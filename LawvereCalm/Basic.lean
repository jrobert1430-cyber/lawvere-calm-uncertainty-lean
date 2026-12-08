import Mathlib.Order.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Lawvere-Enriched Posets and Splitting Conditions

A `LawverePoset` enriches a partial order `(X, ≤)` with a finite-valued directed
Lawvere metric `ldist : X → X → ℝ` satisfying:
- nonnegativity: `0 ≤ ldist x y`
- order faithfulness: `ldist x y = 0 ↔ x ≤ y`
- directed triangle inequality: `ldist x z ≤ ldist x y + ldist y z`

We define three splitting conditions on an intermediate `LawverePoset`:
1. `MeetSplitting`: binary meets exist and satisfy `ldist y₁ (y₁ ⊓ y₂) ≤ ldist y₁ y₂`
   (which automatically forces equality `ldist y₁ (y₁ ⊓ y₂) = ldist y₁ y₂`).
2. `JoinSplitting`: binary joins exist and satisfy `ldist (y₁ ⊔ y₂) y₁ ≤ ldist y₂ y₁`
   (which automatically forces equality `ldist (y₁ ⊔ y₂) y₁ = ldist y₂ y₁`).
3. `InterpSplitting`: a unified generalization asking that every pair `(y₁, y₂)` admit
   either a lower meet-like witness `m ≤ y₁, y₂` or an upper join-like witness `j ≥ y₁, y₂`
   splitting directed distances without inflation. Both `MeetSplitting` and `JoinSplitting`
   imply `InterpSplitting`.
-/

namespace LawvereCalm

/-- A partial order enriched with a faithful finite-valued Lawvere metric. -/
class LawverePoset (X : Type*) extends PartialOrder X where
  ldist : X → X → ℝ
  ldist_nonneg : ∀ x y : X, 0 ≤ ldist x y
  ldist_eq_zero_iff : ∀ x y : X, ldist x y = 0 ↔ x ≤ y
  ldist_triangle : ∀ x y z : X, ldist x z ≤ ldist x y + ldist y z

export LawverePoset (ldist ldist_nonneg ldist_eq_zero_iff ldist_triangle)

section BasicLemmas

variable {X : Type*} [LawverePoset X]

theorem ldist_self (x : X) : ldist x x = 0 :=
  (ldist_eq_zero_iff x x).2 le_rfl

theorem ldist_eq_zero_of_le {x y : X} (h : x ≤ y) : ldist x y = 0 :=
  (ldist_eq_zero_iff x y).2 h

theorem le_of_ldist_eq_zero {x y : X} (h : ldist x y = 0) : x ≤ y :=
  (ldist_eq_zero_iff x y).1 h

theorem le_of_ldist_le_zero {x y : X} (h : ldist x y ≤ 0) : x ≤ y :=
  le_of_ldist_eq_zero (le_antisymm h (ldist_nonneg x y))

theorem ldist_pos_of_not_le {x y : X} (h : ¬ x ≤ y) : 0 < ldist x y :=
  lt_of_le_of_ne (ldist_nonneg x y) (fun heq => h (le_of_ldist_eq_zero heq.symm))

theorem ldist_pos_of_lt {x y : X} (h : x < y) : 0 < ldist y x :=
  ldist_pos_of_not_le (not_le_of_gt h)

/-- Directed distance is antitone in its second argument. -/
theorem ldist_anti_right {x y z : X} (hyz : y ≤ z) : ldist x z ≤ ldist x y := by
  have h := ldist_triangle x y z
  rw [ldist_eq_zero_of_le hyz, add_zero] at h
  exact h

/-- Directed distance is monotone in its first argument. -/
theorem ldist_mono_left {x y z : X} (hxy : x ≤ y) : ldist x z ≤ ldist y z := by
  have h := ldist_triangle x y z
  rw [ldist_eq_zero_of_le hxy, zero_add] at h
  exact h

end BasicLemmas

/-- A `LawverePoset` with binary meets that split directed distances without inflation. -/
class MeetSplitting (Y : Type*) extends LawverePoset Y, SemilatticeInf Y where
  ldist_inf_right_le : ∀ y₁ y₂ : Y, ldist y₁ (y₁ ⊓ y₂) ≤ ldist y₁ y₂

/-- Dual: a `LawverePoset` with binary joins that split directed distances without inflation. -/
class JoinSplitting (Y : Type*) extends LawverePoset Y, SemilatticeSup Y where
  ldist_sup_left_le : ∀ y₁ y₂ : Y, ldist (y₁ ⊔ y₂) y₁ ≤ ldist y₂ y₁

/-- Unified distance-preserving interpolation witness (subsumes both `MeetSplitting` and
`JoinSplitting`, and does not require a lattice structure). -/
class InterpSplitting (Y : Type*) [LawverePoset Y] : Prop where
  exists_witness : ∀ y₁ y₂ : Y,
    (∃ m : Y, m ≤ y₁ ∧ m ≤ y₂ ∧ ldist y₁ m ≤ ldist y₁ y₂ ∧ ldist y₂ m ≤ ldist y₂ y₁) ∨
    (∃ j : Y, y₁ ≤ j ∧ y₂ ≤ j ∧ ldist j y₁ ≤ ldist y₂ y₁ ∧ ldist j y₂ ≤ ldist y₁ y₂)

section SplittingLemmas

theorem ldist_inf_right {Y : Type*} [MeetSplitting Y] (y₁ y₂ : Y) :
    ldist y₁ (y₁ ⊓ y₂) = ldist y₁ y₂ :=
  le_antisymm (MeetSplitting.ldist_inf_right_le y₁ y₂) (ldist_anti_right inf_le_right)

theorem ldist_inf_left {Y : Type*} [MeetSplitting Y] (y₁ y₂ : Y) :
    ldist y₂ (y₁ ⊓ y₂) = ldist y₂ y₁ := by
  rw [inf_comm]
  exact ldist_inf_right y₂ y₁

theorem ldist_sup_left {Y : Type*} [JoinSplitting Y] (y₁ y₂ : Y) :
    ldist (y₁ ⊔ y₂) y₁ = ldist y₂ y₁ :=
  le_antisymm (JoinSplitting.ldist_sup_left_le y₁ y₂) (ldist_mono_left le_sup_right)

theorem ldist_sup_right {Y : Type*} [JoinSplitting Y] (y₁ y₂ : Y) :
    ldist (y₁ ⊔ y₂) y₂ = ldist y₁ y₂ := by
  rw [sup_comm]
  exact ldist_sup_left y₂ y₁

instance (priority := 100) MeetSplitting.toInterpSplitting (Y : Type*) [MeetSplitting Y] :
    InterpSplitting Y where
  exists_witness y₁ y₂ := Or.inl ⟨y₁ ⊓ y₂, inf_le_left, inf_le_right,
    MeetSplitting.ldist_inf_right_le y₁ y₂, le_of_eq (ldist_inf_left y₁ y₂)⟩

instance (priority := 90) JoinSplitting.toInterpSplitting (Y : Type*) [JoinSplitting Y] :
    InterpSplitting Y where
  exists_witness y₁ y₂ := Or.inr ⟨y₁ ⊔ y₂, le_sup_left, le_sup_right,
    JoinSplitting.ldist_sup_left_le y₁ y₂, le_of_eq (ldist_sup_right y₁ y₂)⟩

end SplittingLemmas

end LawvereCalm
