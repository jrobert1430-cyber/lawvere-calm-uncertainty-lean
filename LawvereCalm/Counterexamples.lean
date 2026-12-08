import LawvereCalm.MatrixCalculus
import LawvereCalm.CoordinationLaw
import LawvereCalm.Instances

/-!
# Formally Verified Boundary Counterexamples

Every hypothesis in Main Theorems 1 and 2 is sharp. Here we formally verify all three
adversarial boundary counterexamples inside Lean 4:

1. **Counterexample A (`DiamondPoset`, Non-Meet-Splitting Obstruction — 10× Violation):**
   A valid 4-element `LawverePoset` `{bot, a, b, top}` with `d(a, bot) = d(b, bot) = 10`
   and `d(a, b) = d(b, a) = 1`. All 64 Lawvere triangle inequalities hold, yet
   `d(a, a ⊓ b) = 10 > 1 = d(a, b)` violates `MeetSplitting` (and `InterpSplitting`).
   Explicit queries `Q₁ : BitPoset → DiamondPoset` and `Q₂ : DiamondPoset → NNReal`
   satisfy `L_+(Q₁) = κ(Q₁) = L_+(Q₂) = κ(Q₂) = 1` (matrix product predicts
   `κ(Q₂ ∘ Q₁) ≤ 2`), whereas `κ(Q₂ ∘ Q₁) = 20` — a **10× violation**!

2. **Counterexample B (Strict Sub-Multiplicativity — Lax, Not Exact Homomorphism):**
   `Q₁ : NNReal → L1MonusVec 2` given by `x ↦ (x, max 0 (1 - x))` and
   `Q₂ : L1MonusVec 2 → NNReal` given by `(u, v) ↦ u` satisfy
   `M(Q₂ ∘ Q₁) = (1, 0) < (1, 1) = M(Q₂) * M(Q₁)` strictly!

3. **Counterexample C (Saturating Query Scale-Awareness Obstruction):**
   `Q_sat(x) = max 0 (1 - 10 * x)` on `NNReal` has exact global retraction modulus
   `κ(Q_sat) = 10`, yet at scale `Δ = 1` its exact scale-`Δ` retraction modulus is
   `κ_1(Q_sat) = 1 < 10`, refuting any naive scale-blind lower bound
   `ε_retract * f_coord ≥ κ(Q) * r`.
-/

namespace LawvereCalm.Counterexamples

/-! ### Counterexample A: 4-Element Non-Meet-Splitting Diamond Poset -/

/-- Two-element chain `{0 < 1}` with `ldist 1 0 = 1`. -/
inductive BitPoset : Type
  | zero
  | one
  deriving DecidableEq

namespace BitPoset

def le : BitPoset → BitPoset → Prop
  | zero, _ => True
  | one, one => True
  | one, zero => False

def dist : BitPoset → BitPoset → ℝ
  | one, zero => 1
  | _, _ => 0

instance : LawverePoset BitPoset where
  le := le
  le_refl x := by cases x <;> trivial
  le_trans x y z h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [le]
  le_antisymm x y h1 h2 := by cases x <;> cases y <;> simp_all [le]
  ldist := dist
  ldist_nonneg x y := by cases x <;> cases y <;> simp [dist]
  ldist_eq_zero_iff x y := by cases x <;> cases y <;> simp [dist, le]
  ldist_triangle x y z := by cases x <;> cases y <;> cases z <;> norm_num [dist]

end BitPoset

/-- 4-element diamond poset `{bot, a, b, top}` violating `MeetSplitting` and `JoinSplitting`. -/
inductive DiamondPoset : Type
  | bot
  | a
  | b
  | top
  deriving DecidableEq

namespace DiamondPoset

def le : DiamondPoset → DiamondPoset → Prop
  | bot, _ => True
  | _, top => True
  | a, a => True
  | b, b => True
  | _, _ => False

def dist : DiamondPoset → DiamondPoset → ℝ
  | bot, _ => 0
  | _, top => 0
  | a, a => 0
  | b, b => 0
  | a, b => 1
  | b, a => 1
  | a, bot => 10
  | b, bot => 10
  | top, bot => 10
  | top, a => 10
  | top, b => 10

instance : LawverePoset DiamondPoset where
  le := le
  le_refl x := by cases x <;> trivial
  le_trans x y z h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [le]
  le_antisymm x y h1 h2 := by cases x <;> cases y <;> simp_all [le]
  ldist := dist
  ldist_nonneg x y := by cases x <;> cases y <;> norm_num [dist]
  ldist_eq_zero_iff x y := by cases x <;> cases y <;> simp [dist, le]
  ldist_triangle x y z := by cases x <;> cases y <;> cases z <;> norm_num [dist]

/-- `DiamondPoset` fails `InterpSplitting` (and hence both `MeetSplitting` and `JoinSplitting`):
`a ⊓ b = bot` has `ldist a bot = 10 > 1 = ldist a b`, and `a ⊔ b = top` has
`ldist top a = 10 > 1 = ldist b a`. -/
theorem not_interpSplitting : ¬ InterpSplitting DiamondPoset := by
  intro h
  rcases h.exists_witness DiamondPoset.a DiamondPoset.b with
    ⟨m, hm1, hm2, hdm1, _⟩ | ⟨j, hj1, hj2, hdj1, _⟩
  · cases m with
    | bot =>
      have : (10 : ℝ) ≤ 1 := hdm1
      linarith
    | a => exact hm2
    | b => exact hm1
    | top => exact hm1
  · cases j with
    | top =>
      have : (10 : ℝ) ≤ 1 := hdj1
      linarith
    | a => exact hj2
    | b => exact hj1
    | bot => exact hj1

/-- `Q1_diamond : BitPoset → DiamondPoset` sending `0 ↦ a`, `1 ↦ b`. -/
def Q1_diamond : BitPoset → DiamondPoset
  | .zero => .a
  | .one => .b

/-- `Q2_diamond : DiamondPoset → NNReal` sending `bot ↦ 10`, `a ↦ 20`, `b ↦ 0`, `top ↦ 10`. -/
def Q2_diamond : DiamondPoset → NNReal
  | .bot => 10
  | .a => 20
  | .b => 0
  | .top => 10

theorem Q1_diamond_bounds :
    IsForwardBound Q1_diamond 1 ∧ IsRetractionBound Q1_diamond 1 := by
  constructor
  · refine ⟨zero_le_one, ?_⟩
    intro x x' hle
    cases x <;> cases x'
    · simp [Q1_diamond, ldist, BitPoset.dist, dist]
    · simp [Q1_diamond, ldist, BitPoset.dist, dist]
    · exact False.elim hle
    · simp [Q1_diamond, ldist, BitPoset.dist, dist]
  · refine ⟨zero_le_one, ?_⟩
    intro x x' hle
    cases x <;> cases x'
    · simp [Q1_diamond, ldist, BitPoset.dist, dist]
    · simp [Q1_diamond, ldist, BitPoset.dist, dist]
    · exact False.elim hle
    · simp [Q1_diamond, ldist, BitPoset.dist, dist]

theorem Q2_diamond_bounds :
    IsForwardBound Q2_diamond 1 ∧ IsRetractionBound Q2_diamond 1 := by
  constructor
  · refine ⟨zero_le_one, ?_⟩
    intro y y' hle
    cases y <;> cases y' <;>
      first | exact False.elim hle | (norm_num [Q2_diamond, ldist, dist])
  · refine ⟨zero_le_one, ?_⟩
    intro y y' hle
    cases y <;> cases y' <;>
      first | exact False.elim hle | (norm_num [Q2_diamond, ldist, dist])

/-- Exact moduli of `Q1_diamond` and `Q2_diamond` are all `1`. -/
theorem Q1_diamond_moduli :
    forwardModulus Q1_diamond = 1 ∧ retractionModulus Q1_diamond = 1 := by
  have hb := Q1_diamond_bounds
  constructor
  · apply le_antisymm (forwardModulus_le_of_isBound hb.1)
    have hmem : ldist (Q1_diamond .one) (Q1_diamond .zero) / ldist BitPoset.one BitPoset.zero ∈
        forwardRatioSet Q1_diamond := by
      refine Or.inr ⟨.zero, .one, trivial, by norm_num [ldist, BitPoset.dist], rfl⟩
    have hle := le_csSup (forwardRatioSet_bddAbove hb.1) hmem
    norm_num [Q1_diamond, ldist, dist, BitPoset.dist] at hle
    exact hle
  · apply le_antisymm (retractionModulus_le_of_isBound hb.2)
    have hmem : ldist (Q1_diamond .zero) (Q1_diamond .one) / ldist BitPoset.one BitPoset.zero ∈
        retractionRatioSet Q1_diamond := by
      refine Or.inr ⟨.zero, .one, trivial, by norm_num [ldist, BitPoset.dist], rfl⟩
    have hle := le_csSup (retractionRatioSet_bddAbove hb.2) hmem
    norm_num [Q1_diamond, ldist, dist, BitPoset.dist] at hle
    exact hle

theorem Q2_diamond_moduli :
    forwardModulus Q2_diamond = 1 ∧ retractionModulus Q2_diamond = 1 := by
  have hb := Q2_diamond_bounds
  constructor
  · apply le_antisymm (forwardModulus_le_of_isBound hb.1)
    have hmem : ldist (Q2_diamond .a) (Q2_diamond .bot) / ldist DiamondPoset.a DiamondPoset.bot ∈
        forwardRatioSet Q2_diamond := by
      refine Or.inr ⟨.bot, .a, trivial, by norm_num [ldist, dist], rfl⟩
    have hle := le_csSup (forwardRatioSet_bddAbove hb.1) hmem
    norm_num [Q2_diamond, ldist, dist] at hle
    exact hle
  · apply le_antisymm (retractionModulus_le_of_isBound hb.2)
    have hmem : ldist (Q2_diamond .bot) (Q2_diamond .b) / ldist DiamondPoset.b DiamondPoset.bot ∈
        retractionRatioSet Q2_diamond := by
      refine Or.inr ⟨.bot, .b, trivial, by norm_num [ldist, dist], rfl⟩
    have hle := le_csSup (retractionRatioSet_bddAbove hb.2) hmem
    norm_num [Q2_diamond, ldist, dist] at hle
    exact hle

/-- **Counterexample A (10× Chain-Rule Violation Without Meet/Interp-Splitting).**
`M(Q₂) * M(Q₁)` predicts retraction bound `1*1 + 1*1 = 2`, whereas `Q₂ ∘ Q₁` achieves
exact retraction modulus `20` (ten times the predicted bound!). -/
theorem diamond_tenfold_violation :
    retractionModulus (Q2_diamond ∘ Q1_diamond) = 20 ∧
      forwardModulus Q2_diamond * retractionModulus Q1_diamond +
        retractionModulus Q2_diamond * forwardModulus Q1_diamond = 2 := by
  have h20_bound : IsRetractionBound (Q2_diamond ∘ Q1_diamond) 20 := by
    refine ⟨by norm_num, ?_⟩
    intro x x' hle
    cases x <;> cases x' <;>
      first | exact False.elim hle | (norm_num [Q1_diamond, Q2_diamond, ldist, BitPoset.dist])
  have h20_eq : retractionModulus (Q2_diamond ∘ Q1_diamond) = 20 := by
    apply le_antisymm (retractionModulus_le_of_isBound h20_bound)
    have hmem :
        ldist ((Q2_diamond ∘ Q1_diamond) .zero) ((Q2_diamond ∘ Q1_diamond) .one) /
          ldist BitPoset.one BitPoset.zero ∈ retractionRatioSet (Q2_diamond ∘ Q1_diamond) :=
      Or.inr ⟨.zero, .one, trivial, by norm_num [ldist, BitPoset.dist], rfl⟩
    have hle := le_csSup (retractionRatioSet_bddAbove h20_bound) hmem
    norm_num [Q1_diamond, Q2_diamond, ldist, BitPoset.dist] at hle
    exact hle
  obtain ⟨hL1, hK1⟩ := Q1_diamond_moduli
  obtain ⟨hL2, hK2⟩ := Q2_diamond_moduli
  refine ⟨h20_eq, ?_⟩
  rw [hL1, hK1, hL2, hK2]
  norm_num

end DiamondPoset

/-! ### Counterexample B: Strict Sub-Multiplicativity (Lax, Not Exact Homomorphism) -/

/-- `Q1_lax(x) = (x, max 0 (1 - x))` from `ℝ≥0` to `L1MonusVec 2`. -/
noncomputable def Q1_lax (x : NNReal) : L1MonusVec 2 :=
  ⟨fun i => match i.val with
    | 0 => x
    | _ => ⟨max 0 (1 - (x : ℝ)), le_max_left 0 _⟩⟩

/-- `Q2_lax(u, v) = u` projecting out the first coordinate. -/
def Q2_lax (y : L1MonusVec 2) : NNReal :=
  y.coords 0

theorem Q1_lax_bounds : IsForwardBound Q1_lax 1 ∧ IsRetractionBound Q1_lax 1 := by
  constructor
  · refine ⟨zero_le_one, ?_⟩
    intro x x' hle
    have hleR : (x : ℝ) ≤ (x' : ℝ) := NNReal.coe_le_coe.2 hle
    change (∑ i : Fin 2, ldist ((Q1_lax x').coords i) ((Q1_lax x).coords i)) ≤
      1 * max 0 ((x' : ℝ) - (x : ℝ))
    rw [Fin.sum_univ_two]
    change max 0 ((x' : ℝ) - (x : ℝ)) +
        max 0 (max 0 (1 - (x' : ℝ)) - max 0 (1 - (x : ℝ))) ≤
      1 * max 0 ((x' : ℝ) - (x : ℝ))
    have h2 : max 0 (max 0 (1 - (x' : ℝ)) - max 0 (1 - (x : ℝ))) = 0 := by
      apply max_eq_left
      have : max 0 (1 - (x' : ℝ)) ≤ max 0 (1 - (x : ℝ)) := max_le_max_left 0 (by linarith)
      linarith
    rw [h2, add_zero, one_mul]
  · refine ⟨zero_le_one, ?_⟩
    intro x x' hle
    have hleR : (x : ℝ) ≤ (x' : ℝ) := NNReal.coe_le_coe.2 hle
    change (∑ i : Fin 2, ldist ((Q1_lax x).coords i) ((Q1_lax x').coords i)) ≤
      1 * max 0 ((x' : ℝ) - (x : ℝ))
    rw [Fin.sum_univ_two]
    change max 0 ((x : ℝ) - (x' : ℝ)) +
        max 0 (max 0 (1 - (x : ℝ)) - max 0 (1 - (x' : ℝ))) ≤
      1 * max 0 ((x' : ℝ) - (x : ℝ))
    have h1 : max 0 ((x : ℝ) - (x' : ℝ)) = 0 := max_eq_left (by linarith)
    rw [h1, zero_add, one_mul]
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ (x' : ℝ) - (x : ℝ))]
    simp only [max_le_iff]
    refine ⟨by linarith, ?_⟩
    rcases le_total 0 (1 - (x : ℝ)) with hx | hx
    · rw [max_eq_right hx]
      have hge : 1 - (x' : ℝ) ≤ max 0 (1 - (x' : ℝ)) := le_max_right _ _
      linarith
    · rw [max_eq_left hx]
      have hge : (0 : ℝ) ≤ max 0 (1 - (x' : ℝ)) := le_max_left _ _
      linarith

theorem Q2_lax_bounds : IsForwardBound Q2_lax 1 ∧ IsRetractionBound Q2_lax 0 := by
  constructor
  · refine ⟨zero_le_one, ?_⟩
    intro y y' _
    change ldist (y'.coords 0) (y.coords 0) ≤
      1 * ∑ i : Fin 2, ldist (y'.coords i) (y.coords i)
    rw [one_mul, Fin.sum_univ_two]
    linarith [ldist_nonneg (y'.coords 1) (y.coords 1)]
  · exact (isRetractionBound_zero_iff_monotone Q2_lax).2 (fun _ _ h => h 0)

theorem Q1_lax_moduli : forwardModulus Q1_lax = 1 ∧ retractionModulus Q1_lax = 1 := by
  have hb := Q1_lax_bounds
  constructor
  · apply le_antisymm (forwardModulus_le_of_isBound hb.1)
    have hmem : ldist (Q1_lax 1) (Q1_lax 0) / ldist (1 : NNReal) 0 ∈ forwardRatioSet Q1_lax :=
      Or.inr ⟨0, 1, zero_le_one, by norm_num [ldist], rfl⟩
    have hle := le_csSup (forwardRatioSet_bddAbove hb.1) hmem
    have heval : ldist (Q1_lax 1) (Q1_lax 0) / ldist (1 : NNReal) 0 = 1 := by
      change (∑ i : Fin 2, ldist ((Q1_lax 1).coords i) ((Q1_lax 0).coords i)) /
        max 0 ((1 : ℝ) - 0) = 1
      rw [Fin.sum_univ_two]
      change (max 0 ((1 : ℝ) - 0) + max 0 (max 0 (1 - (1 : ℝ)) - max 0 (1 - (0 : ℝ)))) /
        max 0 ((1 : ℝ) - 0) = 1
      norm_num
    rw [heval] at hle
    exact hle
  · apply le_antisymm (retractionModulus_le_of_isBound hb.2)
    have hmem : ldist (Q1_lax 0) (Q1_lax 1) / ldist (1 : NNReal) 0 ∈ retractionRatioSet Q1_lax :=
      Or.inr ⟨0, 1, zero_le_one, by norm_num [ldist], rfl⟩
    have hle := le_csSup (retractionRatioSet_bddAbove hb.2) hmem
    have heval : ldist (Q1_lax 0) (Q1_lax 1) / ldist (1 : NNReal) 0 = 1 := by
      change (∑ i : Fin 2, ldist ((Q1_lax 0).coords i) ((Q1_lax 1).coords i)) /
        max 0 ((1 : ℝ) - 0) = 1
      rw [Fin.sum_univ_two]
      change (max 0 ((0 : ℝ) - 1) + max 0 (max 0 (1 - (0 : ℝ)) - max 0 (1 - (1 : ℝ)))) /
        max 0 ((1 : ℝ) - 0) = 1
      norm_num
    rw [heval] at hle
    exact hle

theorem Q2_lax_moduli : forwardModulus Q2_lax = 1 ∧ retractionModulus Q2_lax = 0 := by
  have hb := Q2_lax_bounds
  constructor
  · apply le_antisymm (forwardModulus_le_of_isBound hb.1)
    let y0 : L1MonusVec 2 := ⟨fun _ => 0⟩
    let y1 : L1MonusVec 2 := ⟨fun i => if i = 0 then 1 else 0⟩
    have hle01 : y0 ≤ y1 := by intro i; fin_cases i <;> simp [y0, y1]
    have hdist01 : ldist y1 y0 = 1 := by
      change ∑ i : Fin 2, ldist (y1.coords i) (y0.coords i) = 1
      rw [Fin.sum_univ_two]
      norm_num [y0, y1, ldist]
    have hmem : ldist (Q2_lax y1) (Q2_lax y0) / ldist y1 y0 ∈ forwardRatioSet Q2_lax :=
      Or.inr ⟨y0, y1, hle01, by rw [hdist01]; exact zero_lt_one, rfl⟩
    have hle := le_csSup (forwardRatioSet_bddAbove hb.1) hmem
    rw [hdist01] at hle
    norm_num [Q2_lax, y0, y1, ldist] at hle
    exact hle
  · exact le_antisymm (retractionModulus_le_of_isBound hb.2)
      (retractionModulus_nonneg ⟨0, hb.2⟩)

/-- **Counterexample B (Strict Lax Inequality).**
`M(Q₂ ∘ Q₁) = [[1, 0], [0, 1]] < [[1, 1], [1, 1]] = M(Q₂) * M(Q₁)` strictly! -/
theorem strict_submultiplicativity :
    let h1 : HasFiniteMatrix Q1_lax := ⟨⟨1, Q1_lax_bounds.1⟩, ⟨1, Q1_lax_bounds.2⟩⟩
    let h2 : HasFiniteMatrix Q2_lax := ⟨⟨1, Q2_lax_bounds.1⟩, ⟨0, Q2_lax_bounds.2⟩⟩
    matrixModulus (Q2_lax ∘ Q1_lax) (h1.comp h2) <
      matrixModulus Q2_lax h2 * matrixModulus Q1_lax h1 := by
  intro h1 h2
  have hcomp_id : Q2_lax ∘ Q1_lax = (id : NNReal → NNReal) := by
    funext x; rfl
  have hL_comp : forwardModulus (Q2_lax ∘ Q1_lax) = 1 := by
    rw [hcomp_id]
    apply le_antisymm (forwardModulus_le_of_isBound id_isForwardBound)
    have hmem : ldist (1 : NNReal) 0 / ldist (1 : NNReal) 0 ∈ forwardRatioSet (id : NNReal → NNReal) :=
      Or.inr ⟨0, 1, zero_le_one, by norm_num [ldist], rfl⟩
    have hle := le_csSup (forwardRatioSet_bddAbove id_isForwardBound) hmem
    norm_num [ldist] at hle
    exact hle
  have hK_comp : retractionModulus (Q2_lax ∘ Q1_lax) = 0 := by
    rw [hcomp_id]
    exact retractionModulus_eq_zero_of_monotone monotone_id
  rw [RetractMat.lt_iff_entries]
  obtain ⟨hL1, hK1⟩ := Q1_lax_moduli
  obtain ⟨hL2, hK2⟩ := Q2_lax_moduli
  simp only [matrixModulus, RetractMat.mul_fwd, RetractMat.mul_ret,
    hL_comp, hK_comp, hL1, hK1, hL2, hK2]
  norm_num

/-! ### Counterexample C: Saturating Query Scale-Awareness Obstruction -/

/-- Saturating antitone query `Q_sat(x) = max 0 (1 - 10*x)` on `ℝ≥0`. -/
noncomputable def Q_sat (x : NNReal) : NNReal :=
  ⟨max 0 (1 - 10 * (x : ℝ)), le_max_left 0 _⟩

theorem Q_sat_global_retraction_modulus : retractionModulus Q_sat = 10 := by
  have hb : IsRetractionBound Q_sat 10 := by
    refine ⟨by norm_num, ?_⟩
    intro x x' hle
    have hleR : (x : ℝ) ≤ (x' : ℝ) := NNReal.coe_le_coe.2 hle
    change max 0 (max 0 (1 - 10 * (x : ℝ)) - max 0 (1 - 10 * (x' : ℝ))) ≤
      10 * max 0 ((x' : ℝ) - (x : ℝ))
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ (x' : ℝ) - (x : ℝ))]
    simp only [max_le_iff]
    refine ⟨by linarith, ?_⟩
    rcases le_total 0 (1 - 10 * (x : ℝ)) with hx | hx
    · rw [max_eq_right hx]
      have hge : 1 - 10 * (x' : ℝ) ≤ max 0 (1 - 10 * (x' : ℝ)) := le_max_right _ _
      linarith
    · rw [max_eq_left hx]
      have hge : (0 : ℝ) ≤ max 0 (1 - 10 * (x' : ℝ)) := le_max_left _ _
      linarith
  apply le_antisymm (retractionModulus_le_of_isBound hb)
  let x1 : NNReal := ⟨(1 : ℝ) / 10, by norm_num⟩
  have hle01 : (0 : NNReal) ≤ x1 := zero_le
  have hpos01 : 0 < ldist x1 0 := by
    change 0 < max 0 (((1 : ℝ) / 10) - 0)
    norm_num
  have hmem : ldist (Q_sat 0) (Q_sat x1) / ldist x1 0 ∈ retractionRatioSet Q_sat :=
    Or.inr ⟨0, x1, hle01, hpos01, rfl⟩
  have hle := le_csSup (retractionRatioSet_bddAbove hb) hmem
  have heval : ldist (Q_sat 0) (Q_sat x1) / ldist x1 0 = 10 := by
    change max 0 (max 0 (1 - 10 * (0 : ℝ)) - max 0 (1 - 10 * ((1 : ℝ) / 10))) /
      max 0 (((1 : ℝ) / 10) - 0) = 10
    norm_num
  rw [heval] at hle
  exact hle

/-- **Counterexample C (Scale-Awareness Necessity).**
At scale `Δ = 1`, `Q_sat(x) = max 0 (1 - 10*x)` has global `κ(Q_sat) = 10` yet exact
scale-`1` retraction modulus `κ_1(Q_sat) = 1`, so worst-case retraction is bounded by
`1 < 10 = κ(Q_sat) * Δ`. -/
theorem Q_sat_scale_gap :
    retractionModulus Q_sat = 10 ∧
      scaleRetractionModulus Q_sat 1 = 1 ∧
      ∀ st : SpeculativeStep NNReal 1, stepRetraction Q_sat st ≤ 1 := by
  have hb1 : IsScaleRetractionBound Q_sat 1 1 := by
    refine ⟨zero_le_one, ?_⟩
    intro x x' _ _
    change max 0 (max 0 (1 - 10 * (x : ℝ)) - max 0 (1 - 10 * (x' : ℝ))) ≤ 1 * 1
    have h1 : max 0 (1 - 10 * (x : ℝ)) ≤ 1 := by
      simp only [max_le_iff]; exact ⟨zero_le_one, by linarith [x.2]⟩
    have h2 : (0 : ℝ) ≤ max 0 (1 - 10 * (x' : ℝ)) := le_max_left _ _
    simp only [max_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hsc_eq : scaleRetractionModulus Q_sat 1 = 1 := by
    apply le_antisymm (scaleRetractionModulus_le_of_isBound zero_lt_one hb1)
    have hmem : ldist (Q_sat 0) (Q_sat 1) / 1 ∈ scaleRetractionRatioSet Q_sat 1 :=
      Or.inr ⟨0, 1, zero_le_one, by norm_num [ldist], rfl⟩
    have hle := le_csSup (scaleRetractionRatioSet_bddAbove zero_lt_one hb1) hmem
    have heval : ldist (Q_sat 0) (Q_sat 1) / 1 = 1 := by
      change max 0 (max 0 (1 - 10 * (0 : ℝ)) - max 0 (1 - 10 * (1 : ℝ))) / 1 = 1
      norm_num
    rw [heval] at hle
    exact hle
  refine ⟨Q_sat_global_retraction_modulus, hsc_eq, fun st => ?_⟩
  have h := hb1.2 st.x_local st.x_merged st.grow_only st.mass_budget
  simpa [stepRetraction] using h

end LawvereCalm.Counterexamples
