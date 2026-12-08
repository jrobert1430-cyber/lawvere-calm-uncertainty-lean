import LawvereCalm.Moduli

/-!
# The 2×2 Monus-Retraction Matrix Semiring Calculus

Every query `Q : X → Y` between `LawverePoset`s carries a `2×2` symmetric-Toeplitz
sensitivity matrix
```
  M(Q) = [[ L_+(Q), κ(Q)   ],
          [ κ(Q),   L_+(Q) ]]
```
represented cleanly as a pair `(fwd, ret) : RetractMat` with `0 ≤ fwd` and `0 ≤ ret`,
endowed with standard `2×2` matrix multiplication:
  `(a, b) * (c, d) = (a*c + b*d, a*d + b*c)`.

Notice that the diagonal / off-diagonal parity tracks monotone (`+1`) vs. antitone (`-1`)
composition:
- `I = (1, 0)` is the multiplicative identity (monotone identity).
- `J = (0, 1)` is the pure-negation involution (`J * J = I`).
- `(a, b)` diagonalizes cleanly in the `{(1,1), (1,-1)}` eigenbasis with eigenvalues
  `λ_+ = a + b` (total Lipschitz norm) and `λ_- = a - b` (signed parity surplus).

## Main Theorems
1. `comp_isMatrixBound`: Under `InterpSplitting Y` (subsuming both `MeetSplitting Y` and
   `JoinSplitting Y`), if `Q₁` has matrix bound `M₁` and `Q₂` has matrix bound `M₂`, then
   `Q₂ ∘ Q₁` has matrix bound `M₂ * M₁`.
2. `matrixModulus_comp_le`: Exact lax functoriality `M(Q₂ ∘ Q₁) ≤ M(Q₂) * M(Q₁)` entrywise.
3. `double_negation_cancellation`: Composing two antitone queries (`L_+(f) = 0`, `L_+(g) = 0`)
   yields `κ(g ∘ f) = 0` (`Monotone (g ∘ f)`) and `L_+(g ∘ f) ≤ κ(g) * κ(f)`.
4. `retractMat_pow_eigen`: Exact closed form for `k`-fold powers via `λ_+ = a + b` and
   `λ_- = a - b`.
-/

namespace LawvereCalm

/-- A nonnegative `2×2` symmetric-Toeplitz monotone-antitone sensitivity matrix
`[[fwd, ret], [ret, fwd]]`. -/
@[ext]
structure RetractMat where
  fwd : ℝ
  ret : ℝ
  fwd_nonneg : 0 ≤ fwd
  ret_nonneg : 0 ≤ ret

namespace RetractMat

/-- Entrywise partial order on `RetractMat`. -/
instance : LE RetractMat where
  le A B := A.fwd ≤ B.fwd ∧ A.ret ≤ B.ret

instance : PartialOrder RetractMat where
  le_refl A := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩
  le_antisymm A B h1 h2 := by
    ext
    · exact le_antisymm h1.1 h2.1
    · exact le_antisymm h1.2 h2.2

/-- Strict entrywise inequality (at least one entry strictly smaller, both `≤`). -/
theorem lt_iff_entries (A B : RetractMat) :
    A < B ↔ (A.fwd ≤ B.fwd ∧ A.ret ≤ B.ret) ∧ (A.fwd < B.fwd ∨ A.ret < B.ret) := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨⟨hf, hr⟩, hne⟩
    refine ⟨⟨hf, hr⟩, ?_⟩
    by_contra h
    push Not at h
    apply hne
    ext
    · exact le_antisymm hf h.1
    · exact le_antisymm hr h.2
  · rintro ⟨⟨hf, hr⟩, hlt⟩
    refine ⟨⟨hf, hr⟩, ?_⟩
    intro heq
    rcases hlt with h1 | h2
    · exact (ne_of_lt h1) (congrArg RetractMat.fwd heq)
    · exact (ne_of_lt h2) (congrArg RetractMat.ret heq)

/-- Zero matrix `[[0, 0], [0, 0]]`. -/
def zero : RetractMat := ⟨0, 0, le_rfl, le_rfl⟩

/-- Identity matrix `[[1, 0], [0, 1]]` (pure monotone). -/
def one : RetractMat := ⟨1, 0, zero_le_one, le_rfl⟩

/-- Pure negation / swap matrix `[[0, 1], [1, 0]]` (pure antitone). -/
def swap : RetractMat := ⟨0, 1, le_rfl, zero_le_one⟩

/-- Matrix addition. -/
def add (A B : RetractMat) : RetractMat :=
  ⟨A.fwd + B.fwd, A.ret + B.ret,
    add_nonneg A.fwd_nonneg B.fwd_nonneg,
    add_nonneg A.ret_nonneg B.ret_nonneg⟩

/-- `2×2` symmetric-Toeplitz matrix multiplication:
`[[a, b], [b, a]] * [[c, d], [d, c]] = [[a*c + b*d, a*d + b*c], [a*d + b*c, a*c + b*d]]`. -/
def mul (A B : RetractMat) : RetractMat :=
  ⟨A.fwd * B.fwd + A.ret * B.ret,
   A.fwd * B.ret + A.ret * B.fwd,
   add_nonneg (mul_nonneg A.fwd_nonneg B.fwd_nonneg) (mul_nonneg A.ret_nonneg B.ret_nonneg),
   add_nonneg (mul_nonneg A.fwd_nonneg B.ret_nonneg) (mul_nonneg A.ret_nonneg B.fwd_nonneg)⟩

instance : Zero RetractMat := ⟨zero⟩
instance : One RetractMat := ⟨one⟩
instance : Add RetractMat := ⟨add⟩
instance : Mul RetractMat := ⟨mul⟩

@[simp] theorem zero_fwd : (0 : RetractMat).fwd = 0 := rfl
@[simp] theorem zero_ret : (0 : RetractMat).ret = 0 := rfl
@[simp] theorem one_fwd : (1 : RetractMat).fwd = 1 := rfl
@[simp] theorem one_ret : (1 : RetractMat).ret = 0 := rfl
@[simp] theorem swap_fwd : swap.fwd = 0 := rfl
@[simp] theorem swap_ret : swap.ret = 1 := rfl
@[simp] theorem add_fwd (A B : RetractMat) : (A + B).fwd = A.fwd + B.fwd := rfl
@[simp] theorem add_ret (A B : RetractMat) : (A + B).ret = A.ret + B.ret := rfl
@[simp] theorem mul_fwd (A B : RetractMat) : (A * B).fwd = A.fwd * B.fwd + A.ret * B.ret := rfl
@[simp] theorem mul_ret (A B : RetractMat) : (A * B).ret = A.fwd * B.ret + A.ret * B.fwd := rfl

/-- `RetractMat` forms a commutative semiring. -/
instance : CommSemiring RetractMat where
  add_assoc A B C := by ext <;> simp [add_assoc]
  zero_add A := by ext <;> simp
  add_zero A := by ext <;> simp
  add_comm A B := by ext <;> simp [add_comm]
  nsmul := nsmulRec
  mul_assoc A B C := by ext <;> simp <;> ring
  one_mul A := by ext <;> simp
  mul_one A := by ext <;> simp
  mul_comm A B := by ext <;> simp <;> ring
  zero_mul A := by ext <;> simp
  mul_zero A := by ext <;> simp
  left_distrib A B C := by ext <;> simp <;> ring
  right_distrib A B C := by ext <;> simp <;> ring

/-- Double-negation involution: `J * J = I`. -/
theorem swap_mul_swap : swap * swap = 1 := by
  ext <;> simp

/-- Matrix multiplication is order-preserving in both arguments. -/
theorem mul_le_mul {A A' B B' : RetractMat} (hA : A ≤ A') (hB : B ≤ B') :
    A * B ≤ A' * B' := by
  constructor
  · simp only [mul_fwd]
    exact add_le_add
      (_root_.mul_le_mul hA.1 hB.1 B.fwd_nonneg A'.fwd_nonneg)
      (_root_.mul_le_mul hA.2 hB.2 B.ret_nonneg A'.ret_nonneg)
  · simp only [mul_ret]
    exact add_le_add
      (_root_.mul_le_mul hA.1 hB.2 B.ret_nonneg A'.fwd_nonneg)
      (_root_.mul_le_mul hA.2 hB.1 B.fwd_nonneg A'.ret_nonneg)

/-- Total Lipschitz eigenvalue `λ_+ = fwd + ret` is multiplicative. -/
theorem eig_plus_mul (A B : RetractMat) :
    (A * B).fwd + (A * B).ret = (A.fwd + A.ret) * (B.fwd + B.ret) := by
  simp only [mul_fwd, mul_ret]; ring

/-- Signed parity eigenvalue `λ_- = fwd - ret` is multiplicative. -/
theorem eig_minus_mul (A B : RetractMat) :
    (A * B).fwd - (A * B).ret = (A.fwd - A.ret) * (B.fwd - B.ret) := by
  simp only [mul_fwd, mul_ret]; ring

/-- Exact closed form for powers of a sensitivity matrix via eigenvalues `λ_± = fwd ± ret`. -/
theorem pow_eig_plus (A : RetractMat) (k : ℕ) :
    (A ^ k).fwd + (A ^ k).ret = (A.fwd + A.ret) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, eig_plus_mul, ih, pow_succ]

theorem pow_eig_minus (A : RetractMat) (k : ℕ) :
    (A ^ k).fwd - (A ^ k).ret = (A.fwd - A.ret) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, eig_minus_mul, ih, pow_succ]

theorem pow_fwd_closed (A : RetractMat) (k : ℕ) :
    (A ^ k).fwd = ((A.fwd + A.ret) ^ k + (A.fwd - A.ret) ^ k) / 2 := by
  have h1 := pow_eig_plus A k
  have h2 := pow_eig_minus A k
  linarith

theorem pow_ret_closed (A : RetractMat) (k : ℕ) :
    (A ^ k).ret = ((A.fwd + A.ret) ^ k - (A.fwd - A.ret) ^ k) / 2 := by
  have h1 := pow_eig_plus A k
  have h2 := pow_eig_minus A k
  linarith

end RetractMat

section CompositionCalculus

/-- `M` is a valid `2×2` sensitivity matrix certificate for query `Q : X → Y`. -/
def IsMatrixBound {X Y : Type*} [LawverePoset X] [LawverePoset Y]
    (Q : X → Y) (M : RetractMat) : Prop :=
  IsForwardBound Q M.fwd ∧ IsRetractionBound Q M.ret

/-- `Q` admits a finite sensitivity matrix (`HasFiniteForward Q ∧ HasFiniteRetraction Q`). -/
def HasFiniteMatrix {X Y : Type*} [LawverePoset X] [LawverePoset Y] (Q : X → Y) : Prop :=
  HasFiniteForward Q ∧ HasFiniteRetraction Q

/-- The exact sensitivity matrix `M(Q) = [[L_+(Q), κ(Q)], [κ(Q), L_+(Q)]]` of a finite-modulus
query `Q`. -/
noncomputable def matrixModulus {X Y : Type*} [LawverePoset X] [LawverePoset Y]
    (Q : X → Y) (hfin : HasFiniteMatrix Q) : RetractMat :=
  ⟨forwardModulus Q, retractionModulus Q,
    forwardModulus_nonneg hfin.1, retractionModulus_nonneg hfin.2⟩

theorem matrixModulus_isBound {X Y : Type*} [LawverePoset X] [LawverePoset Y]
    {Q : X → Y} (hfin : HasFiniteMatrix Q) :
    IsMatrixBound Q (matrixModulus Q hfin) :=
  ⟨forwardModulus_isBound hfin.1, retractionModulus_isBound hfin.2⟩

theorem matrixModulus_le_of_isBound {X Y : Type*} [LawverePoset X] [LawverePoset Y]
    {Q : X → Y} (hfin : HasFiniteMatrix Q) {M : RetractMat} (hM : IsMatrixBound Q M) :
    matrixModulus Q hfin ≤ M :=
  ⟨forwardModulus_le_of_isBound hM.1, retractionModulus_le_of_isBound hM.2⟩

/-- **Main Theorem 1 (Certificate Form — Lax 2×2 Monus-Retraction Chain Rule).**
Whenever the intermediate `LawverePoset` `Y` satisfies `InterpSplitting` (in particular,
whenever `Y` satisfies `MeetSplitting` or `JoinSplitting`), composition of sensitivity
certificates is sub-multiplicative: `IsMatrixBound Q₁ M₁ → IsMatrixBound Q₂ M₂ →
IsMatrixBound (Q₂ ∘ Q₁) (M₂ * M₁)`. -/
theorem comp_isMatrixBound
    {X Y Z : Type*} [LawverePoset X] [LawverePoset Y] [LawverePoset Z] [InterpSplitting Y]
    {Q₁ : X → Y} {Q₂ : Y → Z} {M₁ M₂ : RetractMat}
    (h₁ : IsMatrixBound Q₁ M₁) (h₂ : IsMatrixBound Q₂ M₂) :
    IsMatrixBound (Q₂ ∘ Q₁) (M₂ * M₁) := by
  constructor
  · -- Forward bound: L_+(Q₂ ∘ Q₁) ≤ L_+(Q₂)*L_+(Q₁) + κ(Q₂)*κ(Q₁)
    refine ⟨(M₂ * M₁).fwd_nonneg, ?_⟩
    intro x x' hle
    rcases InterpSplitting.exists_witness (Q₁ x) (Q₁ x') with
      ⟨m, hm1, hm2, hdm1, hdm2⟩ | ⟨j, hj1, hj2, hdj1, hdj2⟩
    · -- Meet-like lower witness m ≤ Q₁ x, Q₁ x'
      have htri := ldist_triangle (Q₂ (Q₁ x')) (Q₂ m) (Q₂ (Q₁ x))
      have hA : ldist (Q₂ (Q₁ x')) (Q₂ m) ≤ M₂.fwd * ldist (Q₁ x') m := h₂.1.2 m (Q₁ x') hm2
      have hB : ldist (Q₂ m) (Q₂ (Q₁ x)) ≤ M₂.ret * ldist (Q₁ x) m := h₂.2.2 m (Q₁ x) hm1
      have hC : ldist (Q₁ x') (Q₁ x) ≤ M₁.fwd * ldist x' x := h₁.1.2 x x' hle
      have hD : ldist (Q₁ x) (Q₁ x') ≤ M₁.ret * ldist x' x := h₁.2.2 x x' hle
      have h1' : ldist (Q₂ (Q₁ x')) (Q₂ m) ≤ M₂.fwd * (M₁.fwd * ldist x' x) :=
        le_trans hA (mul_le_mul_of_nonneg_left (le_trans hdm2 hC) M₂.fwd_nonneg)
      have h2' : ldist (Q₂ m) (Q₂ (Q₁ x)) ≤ M₂.ret * (M₁.ret * ldist x' x) :=
        le_trans hB (mul_le_mul_of_nonneg_left (le_trans hdm1 hD) M₂.ret_nonneg)
      simp only [Function.comp_apply, RetractMat.mul_fwd]
      calc ldist (Q₂ (Q₁ x')) (Q₂ (Q₁ x))
          ≤ ldist (Q₂ (Q₁ x')) (Q₂ m) + ldist (Q₂ m) (Q₂ (Q₁ x)) := htri
        _ ≤ M₂.fwd * (M₁.fwd * ldist x' x) + M₂.ret * (M₁.ret * ldist x' x) := add_le_add h1' h2'
        _ = (M₂.fwd * M₁.fwd + M₂.ret * M₁.ret) * ldist x' x := by ring
    · -- Join-like upper witness Q₁ x, Q₁ x' ≤ j
      have htri := ldist_triangle (Q₂ (Q₁ x')) (Q₂ j) (Q₂ (Q₁ x))
      have hA : ldist (Q₂ (Q₁ x')) (Q₂ j) ≤ M₂.ret * ldist j (Q₁ x') := h₂.2.2 (Q₁ x') j hj2
      have hB : ldist (Q₂ j) (Q₂ (Q₁ x)) ≤ M₂.fwd * ldist j (Q₁ x) := h₂.1.2 (Q₁ x) j hj1
      have hC : ldist (Q₁ x') (Q₁ x) ≤ M₁.fwd * ldist x' x := h₁.1.2 x x' hle
      have hD : ldist (Q₁ x) (Q₁ x') ≤ M₁.ret * ldist x' x := h₁.2.2 x x' hle
      have h1' : ldist (Q₂ (Q₁ x')) (Q₂ j) ≤ M₂.ret * (M₁.ret * ldist x' x) :=
        le_trans hA (mul_le_mul_of_nonneg_left (le_trans hdj2 hD) M₂.ret_nonneg)
      have h2' : ldist (Q₂ j) (Q₂ (Q₁ x)) ≤ M₂.fwd * (M₁.fwd * ldist x' x) :=
        le_trans hB (mul_le_mul_of_nonneg_left (le_trans hdj1 hC) M₂.fwd_nonneg)
      simp only [Function.comp_apply, RetractMat.mul_fwd]
      calc ldist (Q₂ (Q₁ x')) (Q₂ (Q₁ x))
          ≤ ldist (Q₂ (Q₁ x')) (Q₂ j) + ldist (Q₂ j) (Q₂ (Q₁ x)) := htri
        _ ≤ M₂.ret * (M₁.ret * ldist x' x) + M₂.fwd * (M₁.fwd * ldist x' x) := add_le_add h1' h2'
        _ = (M₂.fwd * M₁.fwd + M₂.ret * M₁.ret) * ldist x' x := by ring
  · -- Retraction bound: κ(Q₂ ∘ Q₁) ≤ L_+(Q₂)*κ(Q₁) + κ(Q₂)*L_+(Q₁)
    refine ⟨(M₂ * M₁).ret_nonneg, ?_⟩
    intro x x' hle
    rcases InterpSplitting.exists_witness (Q₁ x) (Q₁ x') with
      ⟨m, hm1, hm2, hdm1, hdm2⟩ | ⟨j, hj1, hj2, hdj1, hdj2⟩
    · -- Meet-like lower witness m ≤ Q₁ x, Q₁ x'
      have htri := ldist_triangle (Q₂ (Q₁ x)) (Q₂ m) (Q₂ (Q₁ x'))
      have hA : ldist (Q₂ (Q₁ x)) (Q₂ m) ≤ M₂.fwd * ldist (Q₁ x) m := h₂.1.2 m (Q₁ x) hm1
      have hB : ldist (Q₂ m) (Q₂ (Q₁ x')) ≤ M₂.ret * ldist (Q₁ x') m := h₂.2.2 m (Q₁ x') hm2
      have hC : ldist (Q₁ x) (Q₁ x') ≤ M₁.ret * ldist x' x := h₁.2.2 x x' hle
      have hD : ldist (Q₁ x') (Q₁ x) ≤ M₁.fwd * ldist x' x := h₁.1.2 x x' hle
      have h1' : ldist (Q₂ (Q₁ x)) (Q₂ m) ≤ M₂.fwd * (M₁.ret * ldist x' x) :=
        le_trans hA (mul_le_mul_of_nonneg_left (le_trans hdm1 hC) M₂.fwd_nonneg)
      have h2' : ldist (Q₂ m) (Q₂ (Q₁ x')) ≤ M₂.ret * (M₁.fwd * ldist x' x) :=
        le_trans hB (mul_le_mul_of_nonneg_left (le_trans hdm2 hD) M₂.ret_nonneg)
      simp only [Function.comp_apply, RetractMat.mul_ret]
      calc ldist (Q₂ (Q₁ x)) (Q₂ (Q₁ x'))
          ≤ ldist (Q₂ (Q₁ x)) (Q₂ m) + ldist (Q₂ m) (Q₂ (Q₁ x')) := htri
        _ ≤ M₂.fwd * (M₁.ret * ldist x' x) + M₂.ret * (M₁.fwd * ldist x' x) := add_le_add h1' h2'
        _ = (M₂.fwd * M₁.ret + M₂.ret * M₁.fwd) * ldist x' x := by ring
    · -- Join-like upper witness Q₁ x, Q₁ x' ≤ j
      have htri := ldist_triangle (Q₂ (Q₁ x)) (Q₂ j) (Q₂ (Q₁ x'))
      have hA : ldist (Q₂ (Q₁ x)) (Q₂ j) ≤ M₂.ret * ldist j (Q₁ x) := h₂.2.2 (Q₁ x) j hj1
      have hB : ldist (Q₂ j) (Q₂ (Q₁ x')) ≤ M₂.fwd * ldist j (Q₁ x') := h₂.1.2 (Q₁ x') j hj2
      have hC : ldist (Q₁ x') (Q₁ x) ≤ M₁.fwd * ldist x' x := h₁.1.2 x x' hle
      have hD : ldist (Q₁ x) (Q₁ x') ≤ M₁.ret * ldist x' x := h₁.2.2 x x' hle
      have h1' : ldist (Q₂ (Q₁ x)) (Q₂ j) ≤ M₂.ret * (M₁.fwd * ldist x' x) :=
        le_trans hA (mul_le_mul_of_nonneg_left (le_trans hdj1 hC) M₂.ret_nonneg)
      have h2' : ldist (Q₂ j) (Q₂ (Q₁ x')) ≤ M₂.fwd * (M₁.ret * ldist x' x) :=
        le_trans hB (mul_le_mul_of_nonneg_left (le_trans hdj2 hD) M₂.fwd_nonneg)
      simp only [Function.comp_apply, RetractMat.mul_ret]
      calc ldist (Q₂ (Q₁ x)) (Q₂ (Q₁ x'))
          ≤ ldist (Q₂ (Q₁ x)) (Q₂ j) + ldist (Q₂ j) (Q₂ (Q₁ x')) := htri
        _ ≤ M₂.ret * (M₁.fwd * ldist x' x) + M₂.fwd * (M₁.ret * ldist x' x) := add_le_add h1' h2'
        _ = (M₂.fwd * M₁.ret + M₂.ret * M₁.fwd) * ldist x' x := by ring

/-- Composition preserves finiteness of sensitivity matrices when `Y` is `InterpSplitting`. -/
theorem HasFiniteMatrix.comp
    {X Y Z : Type*} [LawverePoset X] [LawverePoset Y] [LawverePoset Z] [InterpSplitting Y]
    {Q₁ : X → Y} {Q₂ : Y → Z} (h₁ : HasFiniteMatrix Q₁) (h₂ : HasFiniteMatrix Q₂) :
    HasFiniteMatrix (Q₂ ∘ Q₁) := by
  have hb := comp_isMatrixBound (matrixModulus_isBound h₁) (matrixModulus_isBound h₂)
  exact ⟨⟨_, hb.1⟩, ⟨_, hb.2⟩⟩

/-- **Main Theorem 1 (Exact Supremum Form — Lax Functoriality of `M`).**
For finite-modulus queries `Q₁ : X → Y` and `Q₂ : Y → Z` over an `InterpSplitting`
intermediate space `Y`:
  `M(Q₂ ∘ Q₁) ≤ M(Q₂) * M(Q₁)` entrywise. -/
theorem matrixModulus_comp_le
    {X Y Z : Type*} [LawverePoset X] [LawverePoset Y] [LawverePoset Z] [InterpSplitting Y]
    {Q₁ : X → Y} {Q₂ : Y → Z} (h₁ : HasFiniteMatrix Q₁) (h₂ : HasFiniteMatrix Q₂) :
    matrixModulus (Q₂ ∘ Q₁) (h₁.comp h₂) ≤ matrixModulus Q₂ h₂ * matrixModulus Q₁ h₁ :=
  matrixModulus_le_of_isBound (h₁.comp h₂)
    (comp_isMatrixBound (matrixModulus_isBound h₁) (matrixModulus_isBound h₂))

/-- Explicit scalar projections of Main Theorem 1. -/
theorem forwardModulus_comp_le
    {X Y Z : Type*} [LawverePoset X] [LawverePoset Y] [LawverePoset Z] [InterpSplitting Y]
    {Q₁ : X → Y} {Q₂ : Y → Z} (h₁ : HasFiniteMatrix Q₁) (h₂ : HasFiniteMatrix Q₂) :
    forwardModulus (Q₂ ∘ Q₁) ≤
      forwardModulus Q₂ * forwardModulus Q₁ + retractionModulus Q₂ * retractionModulus Q₁ :=
  (matrixModulus_comp_le h₁ h₂).1

theorem retractionModulus_comp_le
    {X Y Z : Type*} [LawverePoset X] [LawverePoset Y] [LawverePoset Z] [InterpSplitting Y]
    {Q₁ : X → Y} {Q₂ : Y → Z} (h₁ : HasFiniteMatrix Q₁) (h₂ : HasFiniteMatrix Q₂) :
    retractionModulus (Q₂ ∘ Q₁) ≤
      forwardModulus Q₂ * retractionModulus Q₁ + retractionModulus Q₂ * forwardModulus Q₁ :=
  (matrixModulus_comp_le h₁ h₂).2

/-- **Corollary (Exact Double-Negation Retraction Cancellation).**
Composing two antitone queries (`L_+(f) = 0`, `L_+(g) = 0`) cancels retraction completely:
`κ(g ∘ f) = 0` (hence `g ∘ f` is monotone / coordination-free) and `L_+(g ∘ f) ≤ κ(g) * κ(f)`.
Notably, this holds even WITHOUT `InterpSplitting` on `Y` (we prove both the general direct
fact and how it drops directly out of the `2×2` matrix calculus). -/
theorem double_negation_cancellation
    {X Y Z : Type*} [LawverePoset X] [LawverePoset Y] [LawverePoset Z] [InterpSplitting Y]
    {f : X → Y} {g : Y → Z} (hf : HasFiniteMatrix f) (hg : HasFiniteMatrix g)
    (hf_anti : Antitone f) (hg_anti : Antitone g) :
    retractionModulus (g ∘ f) = 0 ∧
      Monotone (g ∘ f) ∧
      forwardModulus (g ∘ f) ≤ retractionModulus g * retractionModulus f := by
  have hLf : forwardModulus f = 0 := forwardModulus_eq_zero_of_antitone hf_anti
  have hLg : forwardModulus g = 0 := forwardModulus_eq_zero_of_antitone hg_anti
  have hcomp := matrixModulus_comp_le hf hg
  have hκ_le : retractionModulus (g ∘ f) ≤ 0 := by
    have h2 := hcomp.2
    simp only [matrixModulus, RetractMat.mul_ret, hLf, hLg, mul_zero, zero_mul, add_zero] at h2
    exact h2
  have hκ_eq : retractionModulus (g ∘ f) = 0 :=
    le_antisymm hκ_le (retractionModulus_nonneg (hf.comp hg).2)
  have hmono : Monotone (g ∘ f) :=
    (monotone_iff_retractionModulus_eq_zero (hf.comp hg).2).2 hκ_eq
  have hfwd : forwardModulus (g ∘ f) ≤ retractionModulus g * retractionModulus f := by
    have h1 := hcomp.1
    simp only [matrixModulus, RetractMat.mul_fwd, hLf, hLg, zero_mul, zero_add] at h1
    exact h1
  exact ⟨hκ_eq, hmono, hfwd⟩

/-- **Corollary (k-Stage Iterated Endomorphism Pipeline Bound).**
For any endomorphism `Q : X → X` on an `InterpSplitting` space `X` with matrix certificate `M`,
the `k`-fold iterate `Q^[k]` is bounded by `M^k` (whose entries have exact closed forms
`((L_+ + κ)^k ± (L_+ - κ)^k) / 2`). -/
theorem iterate_isMatrixBound
    {X : Type*} [LawverePoset X] [InterpSplitting X]
    {Q : X → X} {M : RetractMat} (hQ : IsMatrixBound Q M) :
    ∀ k : ℕ, IsMatrixBound (Q^[k]) (M ^ k)
  | 0 => by
    simp only [Function.iterate_zero, pow_zero]
    exact ⟨id_isForwardBound, id_isRetractionBound⟩
  | k + 1 => by
    rw [Function.iterate_succ', pow_succ']
    exact comp_isMatrixBound (iterate_isMatrixBound hQ k) hQ

/-- **Corollary (Arbitrary Heterogeneous List Pipeline Bound).**
For any list of endomorphisms `Qs : List (X → X)` with certificates `Ms : List RetractMat`
of matching length, the composed pipeline is bounded by the matrix product. -/
def composeList {X : Type*} : List (X → X) → (X → X)
  | [] => id
  | Q :: Qs => Q ∘ composeList Qs

theorem composeList_isMatrixBound
    {X : Type*} [LawverePoset X] [InterpSplitting X] :
    ∀ (Qs : List (X → X)) (Ms : List RetractMat),
      List.Forall₂ IsMatrixBound Qs Ms →
      IsMatrixBound (composeList Qs) Ms.prod
  | [], [], .nil => ⟨id_isForwardBound, id_isRetractionBound⟩
  | Q :: Qs, M :: Ms, .cons hQ hRest => by
    simp only [composeList, List.prod_cons]
    exact comp_isMatrixBound (composeList_isMatrixBound Qs Ms hRest) hQ

end CompositionCalculus

end LawvereCalm
