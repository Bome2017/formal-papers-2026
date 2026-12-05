module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hogancamp, Reuben Demirdjian, Daniel
   Gunlycke, "A Linear Combination of Unitaries Decomposition for the Laplace Operator",
   arXiv:2601.06370 (v1), https://arxiv.org/abs/2601.06370. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06370.VQLSCircuits

/-!
# VQLS Cost Function, Hadamard Test Circuits, Gate Complexity, and Comparison

Formalization of VQLS components from Sections 2.2, 6.2, and 6.3 of Hogancamp, Demirdjian, and
Gunlycke (`arXiv:2601.06370v1`), proved under standard Lean axioms:
- Computational zero state `ketZeroN`, overlaps `vqlsBeta` (Eq. `beta_def`) and `vqlsDelta`
  (Eq. `delta_def`), local cost functions `vqlsLocalCost` and `vqlsLocalCostNorm`
  (Eq. `local_cost`), and matrix-level Hadamard test expectation identities for Figures 1 and 2
  (`hadamardTestBeta_expectation`, `hadamardTestDelta_expectation`).
- Ancilla-slice embeddings `embedZeroAnc` and `embedMinusAnc`, full `(n + 2)`-qubit Hadamard test
  circuits `fig1VqlsCircuit` and `fig2VqlsCircuit`, exact state and $Z_0$-expectation theorems
  (`fig1VqlsCircuit_state`, `fig1VqlsCircuit_expectation`, `fig2VqlsCircuit_state`,
  `fig2VqlsCircuit_expectation`), and the VQLS gate-cost estimate `lemma_vqls_cost`
  (`4 ≤ 6` extra Hadamards, `0` extra $Z$ gates, plus $O(n)$ gates and $|V|, 2|U_b|$).
- Comparison with the Kharazi et al. Dirichlet LCU (`kharaziLcuExpr`), including refutation of the
  printed signs in Eq. `explicit_khar` (`kharaziLcuExpr_ne_A_dir`, `kharaziLcuExpr_ne_neg_A_dir`),
  sharp sign-repaired identities (`kharaziRepairedLcuExpr_eq_A_dir`), Eq. `C_D`
  (`kharazi_sub_paper_cost_eq`), and the quadratic Toffoli advantage `kharazi_sub_paper_cost_ge`.

## Formalization notes
- Eq. `explicit_khar` prints $+2 I^{\otimes n} + \frac{1}{2} S_n + \frac{1}{2} S_n^\dagger +
  \frac{1}{2} S_n C_n(Z) + \frac{1}{2} C_n(Z) S_n^\dagger = A_{n,1}$; this expression equals
  $A_{n,1} + 4 I^{\otimes n}$ (neither $A_{n,1}$ nor $-A_{n,1}$), whereas negating the
  diagonal term gives $A_{n,1}$ and negating the off-diagonal terms gives $-A_{n,1}$.
- In Eq. `local_cost`, `main.tex` prints $2N$ ($N = 2^n$) in place of $2n$; both versions are
  formalized (`vqlsLocalCost` and `vqlsLocalCostNorm`).
- In Section 6.3, Barenco Lemma 7.4 requires $k \ge 5$ for $2|H| + 8(k - 5)|T_3|$, so
  `kharaziTotalCost G n - paperTotalCost G n` satisfies Eq. `C_D` for $n \ge 5$, while the
  symbolic Eq. `C_D` polynomial already satisfies $\ge n|T_3|$ for $n \ge 4$.
-/

public section

namespace Papers.arxiv_2601_06370

open scoped BigOperators Matrix MatrixGroups InnerProductSpace

/-! ### 1. VQLS Overlaps, Local Cost, and Hadamard Tests (Section 2.2) -/

/-- $n$-qubit computational zero state $|\mathbf{0}\rangle \in \mathbb{C}^{2^n}$. -/
def ketZeroN (n : ℕ) : Fin (2 ^ n) → ℂ := fun i ↦ if i.1 = 0 then 1 else 0
theorem ketZeroN_def (n : ℕ) :
    ketZeroN n = fun i : Fin (2 ^ n) ↦ if i.1 = 0 then 1 else 0 := by rfl
@[simp, grind =] theorem ketZeroN_apply (n : ℕ) (i : Fin (2 ^ n)) :
    ketZeroN n i = if i.1 = 0 then 1 else 0 := by rfl

private lemma star_dotProduct_mulVec {N : ℕ} (u : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    star (star u ⬝ᵥ (M *ᵥ u)) = star u ⬝ᵥ (Mᴴ *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul',
    Pi.star_apply, star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_mulVec_conjTranspose {N : ℕ} (u : Fin N → ℂ)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    star (A *ᵥ u) ⬝ᵥ (B *ᵥ u) = star u ⬝ᵥ ((Aᴴ * B) *ᵥ u) := by
  have hstar : star (A *ᵥ u) = star u ᵥ* Aᴴ := by
    ext j; simp [Matrix.mulVec, dotProduct, Matrix.vecMul, star_sum, star_mul', mul_comm]
  rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- VQLS overlap $\beta_{ll'} = \langle \mathbf{0} | V^\dagger R_{l'}^\dagger R_l V |
\mathbf{0} \rangle$ (Eq. `beta_def`). -/
def vqlsBeta {n L : ℕ} (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (l l' : Fin L) : ℂ :=
  star (ketZeroN n) ⬝ᵥ ((Vᴴ * (R l')ᴴ * R l * V) *ᵥ ketZeroN n)
theorem vqlsBeta_def {n L : ℕ} (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (l l' : Fin L) :
    vqlsBeta V R l l' = star (ketZeroN n) ⬝ᵥ ((Vᴴ * (R l')ᴴ * R l * V) *ᵥ ketZeroN n) := by rfl

/-- VQLS overlap $\delta^{(j)}_{ll'} = \langle \mathbf{0} | V^\dagger R_{l'}^\dagger U_b Z_j
U_b^\dagger R_l V | \mathbf{0} \rangle$ (Eq. `delta_def`). -/
def vqlsDelta {n L : ℕ} (V Ub : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (j : Fin n) (l l' : Fin L) : ℂ :=
  star (ketZeroN n) ⬝ᵥ ((Vᴴ * (R l')ᴴ * Ub * pauliZSite n j * Ubᴴ * R l * V) *ᵥ ketZeroN n)
theorem vqlsDelta_def {n L : ℕ} (V Ub : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (j : Fin n) (l l' : Fin L) :
    vqlsDelta V Ub R j l l' = star (ketZeroN n) ⬝ᵥ
      ((Vᴴ * (R l')ᴴ * Ub * pauliZSite n j * Ubᴴ * R l * V) *ᵥ ketZeroN n) := by rfl

/-- VQLS local cost function (Eq. `local_cost` with printed denominator $2N = 2 \cdot 2^n$). -/
noncomputable def vqlsLocalCost {n L : ℕ} (c : Fin L → ℂ)
    (V Ub : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℂ :=
  1 / 2 - (1 / (2 * (2 ^ n : ℂ))) *
    ((∑ j : Fin n, ∑ l : Fin L, ∑ l' : Fin L, c l * star (c l') * vqlsDelta V Ub R j l l') /
      (∑ l : Fin L, ∑ l' : Fin L, c l * star (c l') * vqlsBeta V R l l'))
theorem vqlsLocalCost_def {n L : ℕ} (c : Fin L → ℂ)
    (V Ub : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    vqlsLocalCost c V Ub R = 1 / 2 - (1 / (2 * (2 ^ n : ℂ))) *
      ((∑ j : Fin n, ∑ l : Fin L, ∑ l' : Fin L, c l * star (c l') * vqlsDelta V Ub R j l l') /
        (∑ l : Fin L, ∑ l' : Fin L, c l * star (c l') * vqlsBeta V R l l')) := by rfl

/-- Normalized VQLS local cost function with standard $2n$ qubit-count denominator. -/
noncomputable def vqlsLocalCostNorm {n L : ℕ} (c : Fin L → ℂ)
    (V Ub : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℂ :=
  1 / 2 - (1 / (2 * (n : ℂ))) *
    ((∑ j : Fin n, ∑ l : Fin L, ∑ l' : Fin L, c l * star (c l') * vqlsDelta V Ub R j l l') /
      (∑ l : Fin L, ∑ l' : Fin L, c l * star (c l') * vqlsBeta V R l l'))
theorem vqlsLocalCostNorm_def {n L : ℕ} (c : Fin L → ℂ)
    (V Ub : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    vqlsLocalCostNorm c V Ub R = 1 / 2 - (1 / (2 * (n : ℂ))) *
      ((∑ j : Fin n, ∑ l : Fin L, ∑ l' : Fin L, c l * star (c l') * vqlsDelta V Ub R j l l') /
        (∑ l : Fin L, ∑ l' : Fin L, c l * star (c l') * vqlsBeta V R l l')) := by rfl

/-- Diagonal overlap $\beta_{ll} = 1$ when $V$ and $R_l$ are unitary. -/
theorem vqlsBeta_self_eq_one {n L : ℕ} {V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (l : Fin L)
    (hR : R l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) : vqlsBeta V R l l = 1 := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hV hR
  rw [vqlsBeta_def, Matrix.mul_assoc Vᴴ (R l)ᴴ (R l), hR, Matrix.mul_one, hV, Matrix.one_mulVec,
    dotProduct, Finset.sum_eq_single (0 : Fin (2 ^ n))]
  · simp [ketZeroN_apply]
  · intro i _ hi; simp [ketZeroN_apply, hi]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Conjugate symmetry $\beta_{ll'}^* = \beta_{l'l}$. -/
theorem vqlsBeta_conjTranspose {n L : ℕ} (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (l l' : Fin L) :
    star (vqlsBeta V R l l') = vqlsBeta V R l' l := by
  rw [vqlsBeta_def, vqlsBeta_def, star_dotProduct_mulVec]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Conjugate symmetry $(\delta^{(j)}_{ll'})^* = \delta^{(j)}_{l'l}$. -/
theorem vqlsDelta_conjTranspose {n L : ℕ} (V Ub : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (j : Fin n) (l l' : Fin L) :
    star (vqlsDelta V Ub R j l l') = vqlsDelta V Ub R j l' l := by
  rw [vqlsDelta_def, vqlsDelta_def, star_dotProduct_mulVec]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    pauliZSite_conjTranspose, Matrix.mul_assoc]

private lemma star_map_eq_self {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℂ}
    (hM : ∀ a b, (M a b).im = 0) : M.map star = M := by
  ext a b; exact Complex.ext rfl (by simp [hM a b])

private lemma star_map_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℂ)
    (B : Matrix (Fin b) (Fin c) ℂ) : (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply]

private lemma real_quad_star_eq {n : ℕ} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hm : M.map star = M) :
    star (star (ketZeroN n) ⬝ᵥ (M *ᵥ ketZeroN n)) = star (ketZeroN n) ⬝ᵥ (M *ᵥ ketZeroN n) := by
  have hk : ∀ a, star (ketZeroN n a) = ketZeroN n a := fun a ↦ by
    apply Complex.ext
    · rfl
    · simp only [ketZeroN_apply]; split_ifs <;> simp
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_star, hk i]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hE := congrFun (congrFun hm i) k; simp only [Matrix.map_apply] at hE
  rw [hE, hk k, mul_comm]

/-- Real-valued symmetry for $\beta_{ll'}$: $\beta_{ll'} = \beta_{ll'}^* = \beta_{l'l}$. -/
theorem vqlsBeta_real_symm {n L : ℕ} {V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {l l' : Fin L}
    (hV : ∀ a b, (V a b).im = 0) (hRl : ∀ a b, (R l a b).im = 0)
    (hRl' : ∀ a b, (R l' a b).im = 0) :
    vqlsBeta V R l l' = star (vqlsBeta V R l l') ∧ vqlsBeta V R l l' = vqlsBeta V R l' l := by
  have hct : ∀ A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      Aᴴ.map star = (A.map star)ᴴ := fun A ↦ by ext i j; simp
  have hm : (Vᴴ * (R l')ᴴ * R l * V).map star = Vᴴ * (R l')ᴴ * R l * V := by
    simp only [star_map_mul, hct, star_map_eq_self hV, star_map_eq_self hRl', star_map_eq_self hRl]
  have hs := real_quad_star_eq hm
  exact ⟨hs.symm, hs.symm.trans (vqlsBeta_conjTranspose V R l l')⟩

/-- Real-valued symmetry for $\delta^{(j)}_{ll'}$:
$\delta^{(j)}_{ll'} = (\delta^{(j)}_{ll'})^* = \delta^{(j)}_{l'l}$. -/
theorem vqlsDelta_real_symm {n L : ℕ} {V Ub : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {j : Fin n} {l l' : Fin L}
    (hV : ∀ a b, (V a b).im = 0) (hUb : ∀ a b, (Ub a b).im = 0)
    (hRl : ∀ a b, (R l a b).im = 0) (hRl' : ∀ a b, (R l' a b).im = 0) :
    vqlsDelta V Ub R j l l' = star (vqlsDelta V Ub R j l l') ∧
      vqlsDelta V Ub R j l l' = vqlsDelta V Ub R j l' l := by
  have hct : ∀ A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      Aᴴ.map star = (A.map star)ᴴ := fun A ↦ by ext i j; simp
  have hz : (pauliZSite n j).map star = pauliZSite n j :=
    star_map_eq_self fun a b ↦ by rw [pauliZSite_apply]; split_ifs <;> simp
  have hm : (Vᴴ * (R l')ᴴ * Ub * pauliZSite n j * Ubᴴ * R l * V).map star =
      Vᴴ * (R l')ᴴ * Ub * pauliZSite n j * Ubᴴ * R l * V := by
    simp only [star_map_mul, hct, star_map_eq_self hV, star_map_eq_self hUb,
      star_map_eq_self hRl', star_map_eq_self hRl, hz]
  have hs := real_quad_star_eq hm
  exact ⟨hs.symm, hs.symm.trans (vqlsDelta_conjTranspose V Ub R j l l')⟩

/-- Single-qubit computational state $|0\rangle \in \mathbb{C}^2$. -/
def ketZero : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
theorem ketZero_def : ketZero = fun i : Fin 2 ↦ if i = 0 then 1 else 0 := by rfl
@[simp, grind =] theorem ketZero_apply (i : Fin 2) :
    ketZero i = if i = 0 then 1 else 0 := by rfl

/-- Single-qubit computational state $|1\rangle \in \mathbb{C}^2$. -/
def ketOne : Fin 2 → ℂ := fun i ↦ if i = 1 then 1 else 0
theorem ketOne_def : ketOne = fun i : Fin 2 ↦ if i = 1 then 1 else 0 := by rfl
@[simp, grind =] theorem ketOne_apply (i : Fin 2) :
    ketOne i = if i = 1 then 1 else 0 := by rfl

/-- Kronecker product of two state vectors $u \otimes v \in \mathbb{C}^{a \cdot b}$. -/
def kronVec {a b : ℕ} (u : Fin a → ℂ) (v : Fin b → ℂ) : Fin (a * b) → ℂ :=
  fun i ↦ u i.divNat * v i.modNat
theorem kronVec_def {a b : ℕ} (u : Fin a → ℂ) (v : Fin b → ℂ) :
    kronVec u v = fun i ↦ u i.divNat * v i.modNat := by rfl
@[simp, grind =] theorem kronVec_apply {a b : ℕ} (u : Fin a → ℂ) (v : Fin b → ℂ)
    (i : Fin (a * b)) : kronVec u v i = u i.divNat * v i.modNat := by rfl

private lemma kronMat_mulVec_kronVec {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ)
    (B : Matrix (Fin b) (Fin b) ℂ) (u : Fin a → ℂ) (v : Fin b → ℂ) :
    kronMat A B *ᵥ kronVec u v = kronVec (A *ᵥ u) (B *ᵥ v) := by
  ext i; simp only [Matrix.mulVec, dotProduct, kronVec_apply]
  have hsum : (∑ j : Fin (a * b), kronMat A B i j * (u j.divNat * v j.modNat)) =
      ∑ p : Fin a × Fin b, (A i.divNat p.1 * u p.1) * (B i.modNat p.2 * v p.2) :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun j ↦ by
      simp only [kronMat_apply, finProdFinEquiv_symm_apply]; ring
  rw [hsum, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]

private lemma star_kronVec_dot_kronVec {a b : ℕ} (u₁ u₂ : Fin a → ℂ) (v₁ v₂ : Fin b → ℂ) :
    star (kronVec u₁ v₁) ⬝ᵥ kronVec u₂ v₂ = (star u₁ ⬝ᵥ u₂) * (star v₁ ⬝ᵥ v₂) := by
  simp only [dotProduct, Pi.star_apply, kronVec_apply, star_mul']
  have hsum : (∑ i : Fin (a * b), star (u₁ i.divNat) * star (v₁ i.modNat) *
        (u₂ i.divNat * v₂ i.modNat)) =
      ∑ p : Fin a × Fin b, (star (u₁ p.1) * u₂ p.1) * (star (v₁ p.2) * v₂ p.2) :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i ↦ by
      simp only [finProdFinEquiv_symm_apply]; ring
  rw [hsum, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]

/-- Controlled unitary $C(0; U) = \tau_0 \otimes I_{2^n} + \tau_3 \otimes U$ with ancilla
qubit `0` controlling system qubits `1..n`. -/
def ctrlMat {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 * 2 ^ n)) (Fin (2 * 2 ^ n)) ℂ :=
  kronMat tauZero (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) + kronMat tauThree U
theorem ctrlMat_def {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ctrlMat U = kronMat tauZero (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) + kronMat tauThree U :=
  by rfl

/-- Top-qubit Hadamard gate $H \otimes I_{2^n}$ on `Fin (2 * 2 ^ n)`. -/
noncomputable def topH (n : ℕ) : Matrix (Fin (2 * 2 ^ n)) (Fin (2 * 2 ^ n)) ℂ :=
  kronMat gateH (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
theorem topH_def (n : ℕ) :
    topH n = kronMat gateH (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by rfl

/-- Top-qubit Pauli-$Z$ observable $Z \otimes I_{2^n}$ on `Fin (2 * 2 ^ n)`. -/
def topZ (n : ℕ) : Matrix (Fin (2 * 2 ^ n)) (Fin (2 * 2 ^ n)) ℂ :=
  kronMat gateZ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
theorem topZ_def (n : ℕ) :
    topZ n = kronMat gateZ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by rfl

/-- Initial $(n + 1)$-qubit state $|0\rangle \otimes |\mathbf{0}\rangle$ for Hadamard test
circuits. -/
def hadamardInitState (n : ℕ) : Fin (2 * 2 ^ n) → ℂ := kronVec ketZero (ketZeroN n)
theorem hadamardInitState_def (n : ℕ) :
    hadamardInitState n = kronVec ketZero (ketZeroN n) := by rfl

/-- Figure 1 Hadamard test circuit unitary matrix for $\beta_{ll'}$. -/
noncomputable def hadamardTestBetaMat {n L : ℕ}
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (l l' : Fin L) :
    Matrix (Fin (2 * 2 ^ n)) (Fin (2 * 2 ^ n)) ℂ :=
  topH n * ctrlMat (R l')ᴴ * ctrlMat (R l) * topH n * kronMat 1 V
theorem hadamardTestBetaMat_def {n L : ℕ}
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (l l' : Fin L) :
    hadamardTestBetaMat V R l l' =
      topH n * ctrlMat (R l')ᴴ * ctrlMat (R l) * topH n * kronMat 1 V := by rfl

/-- Figure 2 Hadamard test circuit unitary matrix for $\delta^{(j)}_{ll'}$. -/
noncomputable def hadamardTestDeltaMat {n L : ℕ}
    (V Ub : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (j : Fin n) (l l' : Fin L) :
    Matrix (Fin (2 * 2 ^ n)) (Fin (2 * 2 ^ n)) ℂ :=
  topH n * ctrlMat (R l')ᴴ * kronMat 1 Ub * ctrlMat (pauliZSite n j) * kronMat 1 Ubᴴ *
    ctrlMat (R l) * topH n * kronMat 1 V
theorem hadamardTestDeltaMat_def {n L : ℕ}
    (V Ub : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (j : Fin n) (l l' : Fin L) :
    hadamardTestDeltaMat V Ub R j l l' =
      topH n * ctrlMat (R l')ᴴ * kronMat 1 Ub * ctrlMat (pauliZSite n j) * kronMat 1 Ubᴴ *
        ctrlMat (R l) * topH n * kronMat 1 V := by rfl

private lemma ctrlMat_mulVec_add {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (a b : Fin (2 ^ n) → ℂ) :
    ctrlMat U *ᵥ (kronVec ketZero a + kronVec ketOne b) =
      kronVec ketZero a + kronVec ketOne (U *ᵥ b) := by
  have hz0 : tauZero *ᵥ ketZero = ketZero := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, ketZero]
  have hz1 : tauZero *ᵥ ketOne = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, ketOne]
  have ht0 : tauThree *ᵥ ketZero = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, ketZero]
  have ht1 : tauThree *ᵥ ketOne = ketOne := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, ketOne]
  rw [Matrix.mulVec_add, ctrlMat_def, Matrix.add_mulVec, Matrix.add_mulVec,
    kronMat_mulVec_kronVec, kronMat_mulVec_kronVec, kronMat_mulVec_kronVec,
    kronMat_mulVec_kronVec, hz0, hz1, ht0, ht1, Matrix.one_mulVec]
  ext i; simp [kronVec_apply]

private lemma topH_mulVec_ketZero {n : ℕ} (w : Fin (2 ^ n) → ℂ) :
    topH n *ᵥ kronVec ketZero w =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (kronVec ketZero w + kronVec ketOne w) := by
  have h0 : gateH *ᵥ ketZero = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ketZero + ketOne) := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, ketZero, ketOne]
  rw [topH_def, kronMat_mulVec_kronVec, Matrix.one_mulVec, h0]
  ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, kronVec_apply]; ring

private lemma topH_mulVec_add {n : ℕ} (w u : Fin (2 ^ n) → ℂ) :
    topH n *ᵥ (kronVec ketZero w + kronVec ketOne u) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (kronVec ketZero (w + u) + kronVec ketOne (w - u)) := by
  have h0 : gateH *ᵥ ketZero = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ketZero + ketOne) := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, ketZero, ketOne]
  have h1 : gateH *ᵥ ketOne = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ketZero - ketOne) := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, ketZero, ketOne]
  rw [topH_def, Matrix.mulVec_add, kronMat_mulVec_kronVec, kronMat_mulVec_kronVec,
    Matrix.one_mulVec, Matrix.one_mulVec, h0, h1]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kronVec_apply, Pi.sub_apply]; ring

private lemma topZ_expectation_pair {n : ℕ} (w u : Fin (2 ^ n) → ℂ) :
    let ψ : Fin (2 * 2 ^ n) → ℂ := (1 / 2 : ℂ) • (kronVec ketZero (w + u) + kronVec ketOne (w - u))
    star ψ ⬝ᵥ (topZ n *ᵥ ψ) = (star w ⬝ᵥ u).re := by
  intro ψ
  have gz0 : gateZ *ᵥ ketZero = ketZero := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, ketZero]
  have gz1 : gateZ *ᵥ ketOne = -ketOne := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, ketOne]
  have hZ : topZ n *ᵥ ψ = (1 / 2 : ℂ) • (kronVec ketZero (w + u) - kronVec ketOne (w - u)) := by
    dsimp [ψ]; rw [topZ_def, Matrix.mulVec_smul, Matrix.mulVec_add, kronMat_mulVec_kronVec,
      kronMat_mulVec_kronVec, Matrix.one_mulVec, Matrix.one_mulVec, gz0, gz1]
    ext i; simp [kronVec_apply]; ring
  have hk00 : star ketZero ⬝ᵥ ketZero = 1 := by simp [dotProduct, ketZero]
  have hk01 : star ketZero ⬝ᵥ ketOne = 0 := by simp [dotProduct, ketZero, ketOne]
  have hk10 : star ketOne ⬝ᵥ ketZero = 0 := by simp [dotProduct, ketZero, ketOne]
  have hk11 : star ketOne ⬝ᵥ ketOne = 1 := by simp [dotProduct, ketOne]
  have hre : ((star w ⬝ᵥ u).re : ℂ) = (1 / 2 : ℂ) * (star w ⬝ᵥ u + star (star w ⬝ᵥ u)) := by
    apply Complex.ext <;> simp; ring
  have hwu : star (w + u) ⬝ᵥ (w + u) - star (w - u) ⬝ᵥ (w - u) =
      2 * (star w ⬝ᵥ u + star u ⬝ᵥ w) := by
    simp only [dotProduct, Pi.star_apply, Pi.add_apply, Pi.sub_apply, star_add, star_sub,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hconj : star u ⬝ᵥ w = star (star w ⬝ᵥ u) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hZ]; dsimp [ψ]
  simp only [star_smul, star_add, dotProduct_smul, smul_dotProduct, add_dotProduct, dotProduct_sub]
  rw [star_kronVec_dot_kronVec, star_kronVec_dot_kronVec, star_kronVec_dot_kronVec,
    star_kronVec_dot_kronVec, hk00, hk01, hk10, hk11, show star (1 / 2 : ℂ) = 1 / 2 by norm_num]
  calc (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (1 * _ + 0 * _) - (1 / 2 : ℂ) • (0 * _ + 1 * _)) =
      (1 / 4 : ℂ) * (star (w + u) ⬝ᵥ (w + u) - star (w - u) ⬝ᵥ (w - u)) := by
        simp only [smul_eq_mul]; ring
    _ = ((star w ⬝ᵥ u).re : ℂ) := by rw [hwu, hconj, hre]; ring

private lemma inv_sqrt2_sq_eq_half :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Exact Figure 1 Hadamard test expectation identity:
$\langle \psi_{\mathrm{Fig.1}} | (Z \otimes I) | \psi_{\mathrm{Fig.1}} \rangle =
\mathrm{Re}(\beta_{ll'})$. -/
theorem hadamardTestBeta_expectation {n L : ℕ}
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (l l' : Fin L) :
    let ψ := hadamardTestBetaMat V R l l' *ᵥ hadamardInitState n
    star ψ ⬝ᵥ (topZ n *ᵥ ψ) = (vqlsBeta V R l l').re := by
  intro ψ
  set w : Fin (2 ^ n) → ℂ := V *ᵥ ketZeroN n
  set u : Fin (2 ^ n) → ℂ := ((R l')ᴴ * R l) *ᵥ w
  have hψ : ψ = (1 / 2 : ℂ) • (kronVec ketZero (w + u) + kronVec ketOne (w - u)) := by
    dsimp [ψ, hadamardTestBetaMat, hadamardInitState]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [kronMat_mulVec_kronVec, Matrix.one_mulVec]
    change topH n *ᵥ (ctrlMat (R l')ᴴ *ᵥ (ctrlMat (R l) *ᵥ (topH n *ᵥ kronVec ketZero w))) = _
    rw [topH_mulVec_ketZero, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ctrlMat_mulVec_add, ctrlMat_mulVec_add, Matrix.mulVec_mulVec, topH_mulVec_add w u,
      smul_smul, inv_sqrt2_sq_eq_half]
  rw [hψ, topZ_expectation_pair w u]; congr 1; dsimp [w, u]
  rw [Matrix.mulVec_mulVec, dotProduct_mulVec_conjTranspose, vqlsBeta_def, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

/-- Exact Figure 2 Hadamard test expectation identity:
$\langle \psi_{\mathrm{Fig.2}} | (Z \otimes I) | \psi_{\mathrm{Fig.2}} \rangle =
\mathrm{Re}(\delta^{(j)}_{ll'})$ for unitary $U_b$. -/
theorem hadamardTestDelta_expectation {n L : ℕ}
    {V Ub : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hUb : Ub ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (R : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (j : Fin n) (l l' : Fin L) :
    let ψ := hadamardTestDeltaMat V Ub R j l l' *ᵥ hadamardInitState n
    star ψ ⬝ᵥ (topZ n *ᵥ ψ) = (vqlsDelta V Ub R j l l').re := by
  intro ψ
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hUb
  have hk1 : ∀ (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (a b : Fin (2 ^ n) → ℂ),
      kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) U *ᵥ (kronVec ketZero a + kronVec ketOne b) =
        kronVec ketZero (U *ᵥ a) + kronVec ketOne (U *ᵥ b) := fun U a b ↦ by
    rw [Matrix.mulVec_add, kronMat_mulVec_kronVec, kronMat_mulVec_kronVec, Matrix.one_mulVec,
      Matrix.one_mulVec]
  set w : Fin (2 ^ n) → ℂ := V *ᵥ ketZeroN n
  set u : Fin (2 ^ n) → ℂ := ((R l')ᴴ * Ub * pauliZSite n j * Ubᴴ * R l) *ᵥ w
  have hψ : ψ = (1 / 2 : ℂ) • (kronVec ketZero (w + u) + kronVec ketOne (w - u)) := by
    dsimp [ψ, hadamardTestDeltaMat, hadamardInitState]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [kronMat_mulVec_kronVec, Matrix.one_mulVec]
    change topH n *ᵥ (ctrlMat (R l')ᴴ *ᵥ (kronMat 1 Ub *ᵥ (ctrlMat (pauliZSite n j) *ᵥ
      (kronMat 1 Ubᴴ *ᵥ (ctrlMat (R l) *ᵥ (topH n *ᵥ kronVec ketZero w)))))) = _
    rw [topH_mulVec_ketZero]; simp only [Matrix.mulVec_smul]
    rw [ctrlMat_mulVec_add, hk1, ctrlMat_mulVec_add, hk1,
      Matrix.mulVec_mulVec (M := Ub) (N := Ubᴴ), hUb, Matrix.one_mulVec, ctrlMat_mulVec_add]
    have hu : (R l')ᴴ *ᵥ (Ub *ᵥ (pauliZSite n j *ᵥ (Ubᴴ *ᵥ (R l *ᵥ w)))) = u := by
      dsimp [u]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hu, topH_mulVec_add w u, smul_smul, inv_sqrt2_sq_eq_half]
  rw [hψ, topZ_expectation_pair w u]; congr 1; dsimp [w, u]
  rw [Matrix.mulVec_mulVec, dotProduct_mulVec_conjTranspose, vqlsDelta_def]
  simp only [Matrix.mul_assoc]

/-! ### 2. VQLS Hadamard Test Circuits, Exact Semantics, and Gate Complexity (Section 6.2,
  `lmVQLS`) -/

private lemma finProdFinEquiv_divNat {a b : ℕ} (p : Fin a) (q : Fin b) :
    (finProdFinEquiv (p, q)).divNat = p := by
  have h := finProdFinEquiv.symm_apply_apply (p, q)
  rw [finProdFinEquiv_symm_apply] at h; exact congrArg Prod.fst h

private lemma finProdFinEquiv_modNat {a b : ℕ} (p : Fin a) (q : Fin b) :
    (finProdFinEquiv (p, q)).modNat = q := by
  have h := finProdFinEquiv.symm_apply_apply (p, q)
  rw [finProdFinEquiv_symm_apply] at h; exact congrArg Prod.snd h

private def vqlsPairEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ Fin (2 * 2 ^ n) where
  toFun p := finProdFinEquiv (if p.1 then 1 else 0, QuantumInformation.qubitIndexEquiv n p.2)
  invFun i := (decide (i.divNat = 1), (QuantumInformation.qubitIndexEquiv n).symm i.modNat)
  left_inv p := by
    rcases p with ⟨a, x⟩
    simp only [finProdFinEquiv_divNat, finProdFinEquiv_modNat, Equiv.symm_apply_apply]
    cases a <;> rfl
  right_inv i := by
    have hd : (if decide (i.divNat = 1) then (1 : Fin 2) else 0) = i.divNat := by
      generalize i.divNat = d; fin_cases d <;> rfl
    simp only [hd, Equiv.apply_symm_apply]
    exact (finProdFinEquiv_symm_apply i).symm ▸ finProdFinEquiv.apply_symm_apply i

/-- Embed an `(n + 1)`-qubit state vector `v : Fin (2 * 2 ^ n) → ℂ` into `QubitSpace (n + 2)` on
the $|0\rangle$ slice of the work ancilla `Fin.last (n + 1)`. -/
noncomputable def embedZeroAnc {n : ℕ} (v : Fin (2 * 2 ^ n) → ℂ) :
    QuantumInformation.QubitSpace (n + 2) :=
  ∑ a : Bool, ∑ x : Fin n → Bool,
    v (finProdFinEquiv (if a then 1 else 0, QuantumInformation.qubitIndexEquiv n x)) •
      QuantumInformation.ket (vqlsBits a x false)

theorem embedZeroAnc_def {n : ℕ} (v : Fin (2 * 2 ^ n) → ℂ) :
    embedZeroAnc v = ∑ a : Bool, ∑ x : Fin n → Bool,
      v (finProdFinEquiv (if a then 1 else 0, QuantumInformation.qubitIndexEquiv n x)) •
        QuantumInformation.ket (vqlsBits a x false) := by rfl

/-- Embed an `(n + 1)`-qubit state vector `v : Fin (2 * 2 ^ n) → ℂ` into `QubitSpace (n + 2)` on
the $|-\rangle$ slice of the work ancilla `Fin.last (n + 1)`. -/
noncomputable def embedMinusAnc {n : ℕ} (v : Fin (2 * 2 ^ n) → ℂ) :
    QuantumInformation.QubitSpace (n + 2) :=
  ∑ a : Bool, ∑ x : Fin n → Bool,
    v (finProdFinEquiv (if a then 1 else 0, QuantumInformation.qubitIndexEquiv n x)) •
      ketMinusAnc a x

theorem embedMinusAnc_def {n : ℕ} (v : Fin (2 * 2 ^ n) → ℂ) :
    embedMinusAnc v = ∑ a : Bool, ∑ x : Fin n → Bool,
      v (finProdFinEquiv (if a then 1 else 0, QuantumInformation.qubitIndexEquiv n x)) •
        ketMinusAnc a x := by rfl

private lemma ket_allFalse_eq_embedZeroAnc (n : ℕ) :
    QuantumInformation.ket (fun _ : Fin (n + 2) ↦ false) =
      embedZeroAnc (hadamardInitState n) := by
  have hbits : (fun _ : Fin (n + 2) ↦ false) = vqlsBits false (fun _ ↦ false) false := by
    ext q; rw [vqlsBits_def]; dsimp only; split_ifs <;> rfl
  have hz0 : QuantumInformation.qubitIndexEquiv n (fun _ ↦ false) = 0 := by
    apply Fin.ext; simp [QuantumInformation.qubitIndexEquiv_def]
  rw [hbits, embedZeroAnc_def, Fintype.sum_bool]
  have ht : (∑ x : Fin n → Bool, hadamardInitState n
      (finProdFinEquiv (if true then 1 else 0, QuantumInformation.qubitIndexEquiv n x)) •
        QuantumInformation.ket (vqlsBits true x false)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      simp [hadamardInitState_def, kronVec_apply, finProdFinEquiv_divNat, ketZero_apply]
  rw [ht, zero_add, Finset.sum_eq_single (fun _ : Fin n ↦ false)]
  · simp [hadamardInitState_def, kronVec_apply, finProdFinEquiv_divNat, finProdFinEquiv_modNat,
      ketZero_apply, ketZeroN_apply, hz0]
  · intro x _ hx
    have hne : (QuantumInformation.qubitIndexEquiv n x).1 ≠ 0 := fun h ↦
      hx ((QuantumInformation.qubitIndexEquiv n).injective ((Fin.ext h).trans hz0.symm))
    simp [hadamardInitState_def, kronVec_apply, finProdFinEquiv_modNat, ketZeroN_apply, hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private lemma update_zero_vqlsBits {n : ℕ} (a b : Bool) (x : Fin n → Bool) (g : Bool) :
    Function.update (vqlsBits a x g) 0 b = vqlsBits b x g := by
  ext q
  by_cases hq : q = 0
  · subst hq; simp
  · rw [Function.update_of_ne hq, vqlsBits_def, vqlsBits_def]; dsimp only
    simp [hq]

private lemma update_last_vqlsBits {n : ℕ} (a : Bool) (x : Fin n → Bool) (g g' : Bool) :
    Function.update (vqlsBits a x g) (Fin.last (n + 1)) g' = vqlsBits a x g' := by
  ext q
  by_cases hq : q = Fin.last (n + 1)
  · subst hq; simp
  · rw [Function.update_of_ne hq, vqlsBits_def, vqlsBits_def]; dsimp only
    have hlt : q.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ q.isLt) (Fin.val_ne_of_ne hq)
    split_ifs <;> first | rfl | omega

private lemma hadamardZero_embedZeroAnc {n : ℕ} (v : Fin (2 * 2 ^ n) → ℂ) :
    QuantumInformation.elemCircuitUnitary [.h 0] (embedZeroAnc v) =
      embedZeroAnc (topH n *ᵥ v) := by
  have htop : ∀ (b : Bool) (x : Fin n → Bool),
      (topH n *ᵥ v) (vqlsPairEquiv n (b, x)) =
        ((1 : ℂ) / (Real.sqrt 2 : ℂ)) *
          (v (vqlsPairEquiv n (false, x)) +
            (QuantumInformation.bitSpin b : ℂ) * v (vqlsPairEquiv n (true, x))) := fun b x ↦ by
    rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (vqlsPairEquiv n) _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type, Fintype.sum_bool]
    have hsum : ∀ a : Bool,
        (∑ y : Fin n → Bool, topH n (vqlsPairEquiv n (b, x)) (vqlsPairEquiv n (a, y)) *
          v (vqlsPairEquiv n (a, y))) =
        gateH (if b then 1 else 0) (if a then 1 else 0) * v (vqlsPairEquiv n (a, x)) := fun a ↦ by
      rw [Finset.sum_eq_single x]
      · simp [topH_def, kronMat_apply, vqlsPairEquiv, Matrix.one_apply, finProdFinEquiv_divNat,
          finProdFinEquiv_modNat]
      · intro y _ hy
        have hne := (QuantumInformation.qubitIndexEquiv n).injective.ne hy.symm
        simp [topH_def, kronMat_apply, vqlsPairEquiv, finProdFinEquiv_divNat,
          finProdFinEquiv_modNat, hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hsum true, hsum false]
    cases b <;> simp [gateH_apply, QuantumInformation.bitSpin_false,
      QuantumInformation.bitSpin_true] <;> ring
  rw [embedZeroAnc_def, embedZeroAnc_def, Fintype.sum_bool, Fintype.sum_bool, map_add, map_sum,
    map_sum]
  simp only [QuantumInformation.elemCircuitUnitary_cons, QuantumInformation.elemCircuitUnitary_nil,
    LinearIsometryEquiv.trans_refl, QuantumInformation.elemGateUnitary_h, map_smul,
    QuantumInformation.hadamardOp_ket, vqlsBits_zero, update_zero_vqlsBits,
    QuantumInformation.bitSpin_true, QuantumInformation.bitSpin_false, Complex.ofReal_one,
    Complex.ofReal_neg, one_smul, neg_smul, smul_add, Finset.sum_add_distrib,
    Bool.false_eq_true, ite_true, ite_false]
  have h1 : ∀ x : Fin n → Bool,
      (topH n *ᵥ v) (finProdFinEquiv (1, QuantumInformation.qubitIndexEquiv n x)) •
        QuantumInformation.ket (vqlsBits true x false) =
      v (finProdFinEquiv (0, QuantumInformation.qubitIndexEquiv n x)) •
        ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • QuantumInformation.ket (vqlsBits true x false) -
      v (finProdFinEquiv (1, QuantumInformation.qubitIndexEquiv n x)) •
        ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • QuantumInformation.ket (vqlsBits true x false) := fun x ↦ by
    change (topH n *ᵥ v) (vqlsPairEquiv n (true, x)) • _ = _
    rw [htop true x, QuantumInformation.bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one,
      smul_smul, smul_smul, ← sub_smul]; congr 1
    change _ = v (vqlsPairEquiv n (false, x)) * _ - v (vqlsPairEquiv n (true, x)) * _; ring
  have h0 : ∀ x : Fin n → Bool,
      (topH n *ᵥ v) (finProdFinEquiv (0, QuantumInformation.qubitIndexEquiv n x)) •
        QuantumInformation.ket (vqlsBits false x false) =
      v (finProdFinEquiv (1, QuantumInformation.qubitIndexEquiv n x)) •
        ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • QuantumInformation.ket (vqlsBits false x false) +
      v (finProdFinEquiv (0, QuantumInformation.qubitIndexEquiv n x)) •
        ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • QuantumInformation.ket (vqlsBits false x false) :=
          fun x ↦ by
    change (topH n *ᵥ v) (vqlsPairEquiv n (false, x)) • _ = _
    rw [htop false x, QuantumInformation.bitSpin_false, Complex.ofReal_one,
      smul_smul, smul_smul, ← add_smul]; congr 1
    change _ = v (vqlsPairEquiv n (true, x)) * _ + v (vqlsPairEquiv n (false, x)) * _; ring
  simp_rw [h1, h0, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_neg, Finset.sum_neg_distrib]
  abel

private lemma embedElemCircuit_sysEmbed_ket {n : ℕ}
    (gs : List (QuantumInformation.ElementaryGate n)) (a : Bool) (x : Fin n → Bool) (g : Bool) :
    QuantumInformation.elemCircuitUnitary (QuantumInformation.embedElemCircuit (sysEmbed n) gs)
        (QuantumInformation.ket (vqlsBits a x g)) =
      ∑ y : Fin n → Bool,
        QuantumInformation.qubitOpToMatrix
          (QuantumInformation.elemCircuitUnitary gs).toLinearMap
          (QuantumInformation.qubitIndexEquiv n y) (QuantumInformation.qubitIndexEquiv n x) •
          QuantumInformation.ket (vqlsBits a y g) := by
  ext w
  have hw : w = vqlsBits (w 0) (w ∘ sysEmbed n) (w (Fin.last (n + 1))) := by
    ext q; rw [vqlsBits_def]; dsimp only
    by_cases h0 : q.1 = 0
    · rw [dite_eq_left h0, show q = 0 from Fin.ext h0]
    · rw [dite_eq_right h0]
      by_cases hn : q.1 ≤ n
      · rw [dite_eq_left hn]; exact congrArg w (Fin.ext (by simp; omega))
      · rw [dite_eq_right hn]; exact congrArg w (Fin.ext (by simp; omega))
  rw [QuantumInformation.elemCircuitUnitary_embedElemCircuit]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    QuantumInformation.ket_apply]
  by_cases hcond : w 0 = a ∧ w (Fin.last (n + 1)) = g
  · have hslice : QuantumInformation.restrictSlice (sysEmbed n) w
        (QuantumInformation.ket (vqlsBits a x g)) = QuantumInformation.ket x := by
      ext u; rw [QuantumInformation.restrictSlice_apply, QuantumInformation.ket_apply,
        QuantumInformation.ket_apply]
      have hiff : Function.extend (sysEmbed n) u w = vqlsBits a x g ↔ u = x := by
        refine ⟨fun he ↦ funext fun i ↦ ?_, fun he ↦ ?_⟩
        · have hi := congrFun he (sysEmbed n i)
          rw [(sysEmbed n).injective.extend_apply, vqlsBits_sysEmbed] at hi; exact hi
        · subst he; rw [hw, hcond.1, hcond.2]
          ext q; by_cases h0 : q.1 = 0
          · have hq : q = 0 := Fin.ext h0; subst hq
            rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ ↦ by
              have := congrArg Fin.val hi; simp at this)]
            simp
          · by_cases hn : q.1 ≤ n
            · have hq : q = sysEmbed n ⟨q.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
              rw [hq, (sysEmbed n).injective.extend_apply, vqlsBits_sysEmbed]
            · have hq : q = Fin.last (n + 1) := Fin.ext (by simp; omega); subst hq
              rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ ↦ by
                have hval := congrArg Fin.val hi; rw [sysEmbed_apply, Fin.val_last] at hval
                have := i.isLt; omega)]
              simp
      simp [hiff]
    rw [hslice, Finset.sum_eq_single (w ∘ sysEmbed n)]
    · have hweq : w = vqlsBits a (w ∘ sysEmbed n) g := by rw [← hcond.1, ← hcond.2]; exact hw
      rw [ite_eq_left hweq, mul_one, QuantumInformation.qubitOpToMatrix_apply]
      simp only [Equiv.symm_apply_apply]; rfl
    · intro y _ hy
      have hne : w ≠ vqlsBits a y g := fun h ↦ hy (funext fun i ↦ by
        have hi := congrFun h (sysEmbed n i); simpa using hi.symm)
      rw [ite_eq_right hne, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · have hslice : QuantumInformation.restrictSlice (sysEmbed n) w
        (QuantumInformation.ket (vqlsBits a x g)) = 0 := by
      ext u; rw [QuantumInformation.restrictSlice_apply, QuantumInformation.ket_apply,
        PiLp.zero_apply, ite_eq_right_iff]
      intro he; exfalso; apply hcond; constructor
      · have h0 := congrFun he 0
        rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ ↦ by
          have := congrArg Fin.val hi; simp at this), vqlsBits_zero] at h0
        exact h0
      · have hl := congrFun he (Fin.last (n + 1))
        rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ ↦ by
          have hval := congrArg Fin.val hi; rw [sysEmbed_apply, Fin.val_last] at hval
          have := i.isLt; omega), vqlsBits_last] at hl
        exact hl
    rw [hslice, map_zero, PiLp.zero_apply]; symm
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : w ≠ vqlsBits a y g := fun h ↦
      hcond ⟨by simpa using congrFun h 0, by simpa using congrFun h (Fin.last (n + 1))⟩
    rw [ite_eq_right hne, mul_zero]

private lemma kronOne_mulVec_apply {n : ℕ} (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (v : Fin (2 * 2 ^ n) → ℂ) (a : Bool) (y : Fin n → Bool) :
    (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) M *ᵥ v) (vqlsPairEquiv n (a, y)) =
      ∑ x : Fin n → Bool,
        M (QuantumInformation.qubitIndexEquiv n y) (QuantumInformation.qubitIndexEquiv n x) *
          v (vqlsPairEquiv n (a, x)) := by
  rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (vqlsPairEquiv n) _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [kronMat_apply, vqlsPairEquiv, Matrix.one_apply, finProdFinEquiv_divNat,
      finProdFinEquiv_modNat]
  · intro b _ hba
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hne : (if a then (1 : Fin 2) else 0) ≠ (if b then 1 else 0) := by
      cases a <;> cases b <;> simp_all
    simp [kronMat_apply, vqlsPairEquiv, finProdFinEquiv_divNat,
      finProdFinEquiv_modNat, hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private lemma embedSys_embedZeroAnc {n : ℕ} (gs : List (QuantumInformation.ElementaryGate n))
    (v : Fin (2 * 2 ^ n) → ℂ) :
    QuantumInformation.elemCircuitUnitary (QuantumInformation.embedElemCircuit (sysEmbed n) gs)
        (embedZeroAnc v) =
      embedZeroAnc (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (QuantumInformation.qubitOpToMatrix
          (QuantumInformation.elemCircuitUnitary gs).toLinearMap) *ᵥ v) := by
  rw [embedZeroAnc_def, embedZeroAnc_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  simp_rw [map_smul, embedElemCircuit_sysEmbed_ket, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simpa [vqlsPairEquiv, mul_comm] using (kronOne_mulVec_apply
    (QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary gs).toLinearMap)
    v a y).symm

private lemma embedSys_embedMinusAnc {n : ℕ} (gs : List (QuantumInformation.ElementaryGate n))
    (v : Fin (2 * 2 ^ n) → ℂ) :
    QuantumInformation.elemCircuitUnitary (QuantumInformation.embedElemCircuit (sysEmbed n) gs)
        (embedMinusAnc v) =
      embedMinusAnc (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (QuantumInformation.qubitOpToMatrix
          (QuantumInformation.elemCircuitUnitary gs).toLinearMap) *ᵥ v) := by
  have hketM : ∀ (a : Bool) (x : Fin n → Bool),
      QuantumInformation.elemCircuitUnitary (QuantumInformation.embedElemCircuit (sysEmbed n) gs)
          (ketMinusAnc a x) =
        ∑ y : Fin n → Bool,
          QuantumInformation.qubitOpToMatrix
            (QuantumInformation.elemCircuitUnitary gs).toLinearMap
            (QuantumInformation.qubitIndexEquiv n y) (QuantumInformation.qubitIndexEquiv n x) •
            ketMinusAnc a y := fun a x ↦ by
    rw [ketMinusAnc_def, map_smul, map_sub, embedElemCircuit_sysEmbed_ket,
      embedElemCircuit_sysEmbed_ket, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← smul_sub, smul_comm, ← ketMinusAnc_def]
  rw [embedMinusAnc_def, embedMinusAnc_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  simp_rw [map_smul, hketM, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simpa [vqlsPairEquiv, mul_comm] using (kronOne_mulVec_apply
    (QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary gs).toLinearMap)
    v a y).symm

private lemma prepMinusAnc_embedZeroAnc {n : ℕ} (v : Fin (2 * 2 ^ n) → ℂ) :
    QuantumInformation.elemCircuitUnitary [.x (Fin.last (n + 1)), .h (Fin.last (n + 1))]
      (embedZeroAnc v) = embedMinusAnc v := by
  rw [embedZeroAnc_def, embedMinusAnc_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [QuantumInformation.elemCircuitUnitary_cons, QuantumInformation.elemCircuitUnitary_nil,
    LinearIsometryEquiv.trans_refl, LinearIsometryEquiv.trans_apply,
    QuantumInformation.elemGateUnitary_x, QuantumInformation.elemGateUnitary_h, map_smul,
    QuantumInformation.pauliXLinearIsometryEquiv_ket]
  congr 1
  have hflip : QuantumInformation.bitFlip (Fin.last (n + 1)) (vqlsBits a x false) =
      vqlsBits a x true := by
    ext q; by_cases hq : q = Fin.last (n + 1)
    · subst hq; simp [QuantumInformation.bitFlip_same]
    · rw [QuantumInformation.bitFlip_ne _ hq, vqlsBits_def, vqlsBits_def]; dsimp only
      have hlt : q.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ q.isLt) (Fin.val_ne_of_ne hq)
      split_ifs <;> first | rfl | omega
  rw [hflip, QuantumInformation.hadamardOp_ket, vqlsBits_last, update_last_vqlsBits,
    update_last_vqlsBits, QuantumInformation.bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one,
    neg_smul, one_smul, ← sub_eq_add_neg, ← ketMinusAnc_def]

private lemma unprepMinusAnc_embedMinusAnc {n : ℕ} (v : Fin (2 * 2 ^ n) → ℂ) :
    QuantumInformation.elemCircuitUnitary [.h (Fin.last (n + 1)), .x (Fin.last (n + 1))]
      (embedMinusAnc v) = embedZeroAnc v := by
  have hrev : ([.h (Fin.last (n + 1)), .x (Fin.last (n + 1))] :
      List (QuantumInformation.ElementaryGate (n + 2))) =
      ([.x (Fin.last (n + 1)), .h (Fin.last (n + 1))]).reverse := rfl
  rw [hrev, QuantumInformation.elemCircuitUnitary_reverse, ← prepMinusAnc_embedZeroAnc v,
    LinearIsometryEquiv.symm_apply_apply]

private lemma actsCtrlOnMinusAnc_embedMinusAnc {n : ℕ}
    {U : QuantumInformation.QubitSpace (n + 2) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 2)}
    {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ActsCtrlOnMinusAnc U M)
    (v : Fin (2 * 2 ^ n) → ℂ) :
    U (embedMinusAnc v) = embedMinusAnc (ctrlMat M *ᵥ v) := by
  obtain ⟨hU0, hU1⟩ := (ActsCtrlOnMinusAnc_def U M).mp hU
  have h0 : ∀ y : Fin n → Bool,
      (ctrlMat M *ᵥ v) (vqlsPairEquiv n (false, y)) = v (vqlsPairEquiv n (false, y)) := fun y ↦ by
    rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (vqlsPairEquiv n) _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type, Finset.sum_eq_single false]
    · rw [Finset.sum_eq_single y]
      · simp [ctrlMat_def, kronMat_apply, vqlsPairEquiv, finProdFinEquiv_divNat,
          finProdFinEquiv_modNat]
      · intro x _ hxy
        have hne := (QuantumInformation.qubitIndexEquiv n).injective.ne hxy.symm
        simp [ctrlMat_def, kronMat_apply, vqlsPairEquiv, finProdFinEquiv_divNat,
          finProdFinEquiv_modNat, hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro a _ ha
      have ha1 : a = true := by cases a <;> simp_all
      subst ha1; exact Finset.sum_eq_zero fun x _ ↦ by
        simp [ctrlMat_def, kronMat_apply, vqlsPairEquiv, finProdFinEquiv_divNat]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have h1 : ∀ y : Fin n → Bool,
      (ctrlMat M *ᵥ v) (vqlsPairEquiv n (true, y)) =
        ∑ x : Fin n → Bool,
          M (QuantumInformation.qubitIndexEquiv n y) (QuantumInformation.qubitIndexEquiv n x) *
            v (vqlsPairEquiv n (true, x)) := fun y ↦ by
    rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (vqlsPairEquiv n) _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type, Finset.sum_eq_single true]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [ctrlMat_def, kronMat_apply, vqlsPairEquiv, finProdFinEquiv_divNat,
        finProdFinEquiv_modNat]
    · intro a _ ha
      have ha0 : a = false := by cases a <;> simp_all
      subst ha0; exact Finset.sum_eq_zero fun x _ ↦ by
        simp [ctrlMat_def, kronMat_apply, vqlsPairEquiv, finProdFinEquiv_divNat]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [embedMinusAnc_def, embedMinusAnc_def, Fintype.sum_bool, Fintype.sum_bool, map_add, map_sum,
    map_sum]
  congr 1
  · simp_rw [map_smul, hU1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simpa [vqlsPairEquiv, mul_comm] using (h1 y).symm
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, hU0 y]
    congr 1
    exact (h0 y).symm

private lemma inner_pauliZ0_embedZeroAnc {n : ℕ} (v : Fin (2 * 2 ^ n) → ℂ) :
    ⟪embedZeroAnc v, QuantumInformation.pauliZLinearIsometryEquiv 0 (embedZeroAnc v)⟫_ℂ =
      star v ⬝ᵥ (topZ n *ᵥ v) := by
  have htopZ : ∀ (a : Bool) (x : Fin n → Bool),
      (topZ n *ᵥ v) (vqlsPairEquiv n (a, x)) =
        (QuantumInformation.bitSpin a : ℂ) * v (vqlsPairEquiv n (a, x)) := fun a x ↦ by
    rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (vqlsPairEquiv n) _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single x]
      · cases a <;> simp [topZ_def, kronMat_apply, vqlsPairEquiv, finProdFinEquiv_divNat,
          QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]
      · intro y _ hyx
        have hne := (QuantumInformation.qubitIndexEquiv n).injective.ne hyx.symm
        simp [topZ_def, kronMat_apply, vqlsPairEquiv, finProdFinEquiv_divNat,
          finProdFinEquiv_modNat, hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro b _ hba
      exact Finset.sum_eq_zero fun y _ ↦ by
        cases a <;> cases b <;> simp_all [topZ_def, kronMat_apply, vqlsPairEquiv,
          finProdFinEquiv_divNat]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [dotProduct, ← Fintype.sum_equiv (vqlsPairEquiv n) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type,
    embedZeroAnc_def, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [inner_smul_left, inner_sum, Finset.sum_eq_single a]
  · rw [map_sum, inner_sum, Finset.sum_eq_single x]
    · rw [map_smul, QuantumInformation.pauliZLinearIsometryEquiv_ket, vqlsBits_zero,
        inner_smul_right, inner_smul_right, QuantumInformation.inner_ket_ket,
        ← Complex.star_def, htopZ a x, Pi.star_apply]
      simp only [↓reduceIte, mul_one]
      change star (v (vqlsPairEquiv n (a, x))) *
        (v (vqlsPairEquiv n (a, x)) * (QuantumInformation.bitSpin a : ℂ)) = _
      ring
    · intro y _ hyx
      have hne : vqlsBits a x false ≠ vqlsBits a y false := by simp [Ne.symm hyx]
      rw [map_smul, QuantumInformation.pauliZLinearIsometryEquiv_ket, inner_smul_right,
        inner_smul_right, QuantumInformation.inner_ket_ket]
      simp [hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro b _ hba
    rw [map_sum, inner_sum]
    exact Finset.sum_eq_zero fun y _ ↦ by
      have hne : vqlsBits a x false ≠ vqlsBits b y false := by simp [Ne.symm hba]
      rw [map_smul, QuantumInformation.pauliZLinearIsometryEquiv_ket, inner_smul_right,
        inner_smul_right, QuantumInformation.inner_ket_ket]
      simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private lemma complex_re_eq_of_eq_star {z : ℂ} (h : z = star z) : (z.re : ℂ) = z := by
  have him : z.im = 0 := by
    have h1 := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  exact Complex.ext rfl him.symm

/-- Figure 1 Hadamard test circuit on `(n + 2)` qubits for $\beta_{ll'}$. -/
noncomputable def fig1VqlsCircuit (n : ℕ) (gsV : List (QuantumInformation.ElementaryGate n))
    (α : Fin 3) (l l' : Fin (highDimNumTerms α)) :
    List (QuantumInformation.ElementaryGate (n + 2)) :=
  QuantumInformation.embedElemCircuit (sysEmbed n) gsV ++
    [.h 0, .x (Fin.last (n + 1)), .h (Fin.last (n + 1))] ++
    vqlsLcuCtrlBody n α l ++ (vqlsLcuCtrlBody n α l').reverse ++
    [.h (Fin.last (n + 1)), .x (Fin.last (n + 1)), .h 0]

theorem fig1VqlsCircuit_def (n : ℕ) (gsV : List (QuantumInformation.ElementaryGate n))
    (α : Fin 3) (l l' : Fin (highDimNumTerms α)) :
    fig1VqlsCircuit n gsV α l l' =
      QuantumInformation.embedElemCircuit (sysEmbed n) gsV ++
        [.h 0, .x (Fin.last (n + 1)), .h (Fin.last (n + 1))] ++
        vqlsLcuCtrlBody n α l ++ (vqlsLcuCtrlBody n α l').reverse ++
        [.h (Fin.last (n + 1)), .x (Fin.last (n + 1)), .h 0] := by rfl

/-- Figure 2 Hadamard test circuit on `(n + 2)` qubits for $\delta^{(j)}_{ll'}$. -/
noncomputable def fig2VqlsCircuit (n : ℕ)
    (gsV gsUb : List (QuantumInformation.ElementaryGate n)) (j : Fin n) (α : Fin 3)
    (l l' : Fin (highDimNumTerms α)) :
    List (QuantumInformation.ElementaryGate (n + 2)) :=
  QuantumInformation.embedElemCircuit (sysEmbed n) gsV ++
    [.h 0, .x (Fin.last (n + 1)), .h (Fin.last (n + 1))] ++
    vqlsLcuCtrlBody n α l ++ (QuantumInformation.embedElemCircuit (sysEmbed n) gsUb).reverse ++
    [.toffoli 0 (sysEmbed n j) (Fin.last (n + 1)) (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by rw [sysEmbed_apply, Fin.val_last]; have := j.isLt; omega))] ++
    QuantumInformation.embedElemCircuit (sysEmbed n) gsUb ++
    (vqlsLcuCtrlBody n α l').reverse ++
    [.h (Fin.last (n + 1)), .x (Fin.last (n + 1)), .h 0]

theorem fig2VqlsCircuit_def (n : ℕ)
    (gsV gsUb : List (QuantumInformation.ElementaryGate n)) (j : Fin n) (α : Fin 3)
    (l l' : Fin (highDimNumTerms α)) :
    fig2VqlsCircuit n gsV gsUb j α l l' =
      QuantumInformation.embedElemCircuit (sysEmbed n) gsV ++
        [.h 0, .x (Fin.last (n + 1)), .h (Fin.last (n + 1))] ++
        vqlsLcuCtrlBody n α l ++
        (QuantumInformation.embedElemCircuit (sysEmbed n) gsUb).reverse ++
        [.toffoli 0 (sysEmbed n j) (Fin.last (n + 1)) (Fin.ne_of_val_ne (by simp))
          (Fin.ne_of_val_ne (by rw [sysEmbed_apply, Fin.val_last]; have := j.isLt; omega))] ++
        QuantumInformation.embedElemCircuit (sysEmbed n) gsUb ++
        (vqlsLcuCtrlBody n α l').reverse ++
        [.h (Fin.last (n + 1)), .x (Fin.last (n + 1)), .h 0] := by rfl

/-- Exact final state of the `(n + 2)`-qubit Figure 1 Hadamard test circuit. -/
theorem fig1VqlsCircuit_state {n : ℕ} (hn : 1 ≤ n)
    (gsV : List (QuantumInformation.ElementaryGate n)) (α : Fin 3)
    (l l' : Fin (highDimNumTerms α)) :
    let V := QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary gsV).toLinearMap
    QuantumInformation.elemCircuitUnitary (fig1VqlsCircuit n gsV α l l')
        (QuantumInformation.ket (fun _ : Fin (n + 2) ↦ false)) =
      embedZeroAnc (hadamardTestBetaMat V (oneDimLcuUnitary n α) l l' *ᵥ
        hadamardInitState n) := by
  intro V
  have hsplit : fig1VqlsCircuit n gsV α l l' =
      QuantumInformation.embedElemCircuit (sysEmbed n) gsV ++ [.h 0] ++
        [.x (Fin.last (n + 1)), .h (Fin.last (n + 1))] ++ vqlsLcuCtrlBody n α l ++
        (vqlsLcuCtrlBody n α l').reverse ++ [.h (Fin.last (n + 1)), .x (Fin.last (n + 1))] ++
        [.h 0] := by simp [fig1VqlsCircuit_def, List.append_assoc]
  have hrl := vqlsLcuCtrlBody_acts hn α l
  have hrl' := (vqlsLcuCtrlBody_acts hn α l').symm (oneDimLcuUnitary_mem_unitaryGroup n α l')
  rw [hsplit, ket_allFalse_eq_embedZeroAnc]
  simp only [QuantumInformation.elemCircuitUnitary_append, LinearIsometryEquiv.trans_apply,
    QuantumInformation.elemCircuitUnitary_reverse]
  rw [embedSys_embedZeroAnc, hadamardZero_embedZeroAnc, prepMinusAnc_embedZeroAnc,
    actsCtrlOnMinusAnc_embedMinusAnc hrl, actsCtrlOnMinusAnc_embedMinusAnc hrl',
    unprepMinusAnc_embedMinusAnc, hadamardZero_embedZeroAnc]
  congr 1
  simp only [V, hadamardTestBetaMat_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Exact $Z_0$-expectation of the Figure 1 Hadamard test circuit: equals both `vqlsBeta` and its
real part. -/
theorem fig1VqlsCircuit_expectation {n : ℕ} (hn : 1 ≤ n)
    (gsV : List (QuantumInformation.ElementaryGate n)) (α : Fin 3)
    (l l' : Fin (highDimNumTerms α)) :
    let V := QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary gsV).toLinearMap
    let ψ := QuantumInformation.elemCircuitUnitary (fig1VqlsCircuit n gsV α l l')
      (QuantumInformation.ket (fun _ : Fin (n + 2) ↦ false))
    ⟪ψ, QuantumInformation.pauliZLinearIsometryEquiv 0 ψ⟫_ℂ =
        vqlsBeta V (oneDimLcuUnitary n α) l l' ∧
      ⟪ψ, QuantumInformation.pauliZLinearIsometryEquiv 0 ψ⟫_ℂ =
        ((vqlsBeta V (oneDimLcuUnitary n α) l l').re : ℂ) := by
  intro V ψ
  have hre : ⟪ψ, QuantumInformation.pauliZLinearIsometryEquiv 0 ψ⟫_ℂ =
      ((vqlsBeta V (oneDimLcuUnitary n α) l l').re : ℂ) := by
    have hψ : ψ = embedZeroAnc (hadamardTestBetaMat V (oneDimLcuUnitary n α) l l' *ᵥ
        hadamardInitState n) := fig1VqlsCircuit_state hn gsV α l l'
    rw [hψ, inner_pauliZ0_embedZeroAnc]
    exact hadamardTestBeta_expectation V (oneDimLcuUnitary n α) l l'
  have hreal := (vqlsBeta_real_symm (elemCircuitUnitary_matrix_real gsV)
    (oneDimLcuUnitary_real n α l) (oneDimLcuUnitary_real n α l')).1
  exact ⟨hre.trans (complex_re_eq_of_eq_star hreal), hre⟩

/-- Exact final state of the `(n + 2)`-qubit Figure 2 Hadamard test circuit. -/
theorem fig2VqlsCircuit_state {n : ℕ} (gsV gsUb : List (QuantumInformation.ElementaryGate n))
    (j : Fin n) (α : Fin 3) (l l' : Fin (highDimNumTerms α)) :
    let V := QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary gsV).toLinearMap
    let Ub := QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary gsUb).toLinearMap
    QuantumInformation.elemCircuitUnitary (fig2VqlsCircuit n gsV gsUb j α l l')
        (QuantumInformation.ket (fun _ : Fin (n + 2) ↦ false)) =
      embedZeroAnc (hadamardTestDeltaMat V Ub (oneDimLcuUnitary n α) j l l' *ᵥ
        hadamardInitState n) := by
  intro V Ub
  have hn : 1 ≤ n := by have := j.isLt; omega
  have hrev_ub : (QuantumInformation.embedElemCircuit (sysEmbed n) gsUb).reverse =
      QuantumInformation.embedElemCircuit (sysEmbed n) gsUb.reverse := by
    simp [QuantumInformation.embedElemCircuit_def, List.map_reverse]
  have hmat_ub : QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary gsUb.reverse).toLinearMap = Ubᴴ := by
    rw [QuantumInformation.elemCircuitUnitary_reverse]
    exact QuantumInformation.qubitOpToMatrix_symm _
  have hsplit : fig2VqlsCircuit n gsV gsUb j α l l' =
      QuantumInformation.embedElemCircuit (sysEmbed n) gsV ++ [.h 0] ++
        [.x (Fin.last (n + 1)), .h (Fin.last (n + 1))] ++ vqlsLcuCtrlBody n α l ++
        QuantumInformation.embedElemCircuit (sysEmbed n) gsUb.reverse ++
        [.toffoli 0 (sysEmbed n j) (Fin.last (n + 1)) (Fin.ne_of_val_ne (by simp))
          (Fin.ne_of_val_ne (by rw [sysEmbed_apply, Fin.val_last]; have := j.isLt; omega))] ++
        QuantumInformation.embedElemCircuit (sysEmbed n) gsUb ++
        (vqlsLcuCtrlBody n α l').reverse ++ [.h (Fin.last (n + 1)), .x (Fin.last (n + 1))] ++
        [.h 0] := by simp [fig2VqlsCircuit_def, hrev_ub, List.append_assoc]
  have hrl := vqlsLcuCtrlBody_acts hn α l
  have hrl' := (vqlsLcuCtrlBody_acts hn α l').symm (oneDimLcuUnitary_mem_unitaryGroup n α l')
  rw [hsplit, ket_allFalse_eq_embedZeroAnc]
  simp only [QuantumInformation.elemCircuitUnitary_append, LinearIsometryEquiv.trans_apply,
    QuantumInformation.elemCircuitUnitary_reverse]
  rw [embedSys_embedZeroAnc, hadamardZero_embedZeroAnc, prepMinusAnc_embedZeroAnc,
    actsCtrlOnMinusAnc_embedMinusAnc hrl, embedSys_embedMinusAnc, hmat_ub,
    actsCtrlOnMinusAnc_embedMinusAnc (ctrlZSiteToffoli_acts j), embedSys_embedMinusAnc,
    actsCtrlOnMinusAnc_embedMinusAnc hrl', unprepMinusAnc_embedMinusAnc,
    hadamardZero_embedZeroAnc]
  congr 1
  simp only [V, Ub, hadamardTestDeltaMat_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Exact $Z_0$-expectation of the Figure 2 Hadamard test circuit: equals both `vqlsDelta` and its
real part. -/
theorem fig2VqlsCircuit_expectation {n : ℕ}
    (gsV gsUb : List (QuantumInformation.ElementaryGate n)) (j : Fin n) (α : Fin 3)
    (l l' : Fin (highDimNumTerms α)) :
    let V := QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary gsV).toLinearMap
    let Ub := QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary gsUb).toLinearMap
    let ψ := QuantumInformation.elemCircuitUnitary (fig2VqlsCircuit n gsV gsUb j α l l')
      (QuantumInformation.ket (fun _ : Fin (n + 2) ↦ false))
    ⟪ψ, QuantumInformation.pauliZLinearIsometryEquiv 0 ψ⟫_ℂ =
        vqlsDelta V Ub (oneDimLcuUnitary n α) j l l' ∧
      ⟪ψ, QuantumInformation.pauliZLinearIsometryEquiv 0 ψ⟫_ℂ =
        ((vqlsDelta V Ub (oneDimLcuUnitary n α) j l l').re : ℂ) := by
  intro V Ub ψ
  have hUb : Ub ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
    QuantumInformation.qubitOpToMatrix_unitary_mem_unitaryGroup _
  have hre : ⟪ψ, QuantumInformation.pauliZLinearIsometryEquiv 0 ψ⟫_ℂ =
      ((vqlsDelta V Ub (oneDimLcuUnitary n α) j l l').re : ℂ) := by
    have hψ : ψ = embedZeroAnc (hadamardTestDeltaMat V Ub (oneDimLcuUnitary n α) j l l' *ᵥ
        hadamardInitState n) := fig2VqlsCircuit_state gsV gsUb j α l l'
    rw [hψ, inner_pauliZ0_embedZeroAnc]
    exact hadamardTestDelta_expectation hUb (oneDimLcuUnitary n α) j l l'
  have hreal := (vqlsDelta_real_symm (j := j) (elemCircuitUnitary_matrix_real gsV)
    (elemCircuitUnitary_matrix_real gsUb)
    (oneDimLcuUnitary_real n α l) (oneDimLcuUnitary_real n α l')).1
  exact ⟨hre.trans (complex_re_eq_of_eq_star hreal), hre⟩

/-- VQLS Hadamard-test semantic and gate-complexity estimate: both $\beta_{ll'}$ and
$\delta^{(j)}_{ll'}$ Hadamard-test circuits compute the exact overlaps with `4 ≤ 6` extra Hadamard
gates, `0` extra $Z$ gates, and $O(n)$ extra $X$/CNOT/Toffoli gates outside $V(\theta)$ and $U_b$.
-/
theorem lemma_vqls_cost (n : ℕ) (gsV gsUb : List (QuantumInformation.ElementaryGate n))
    (j : Fin n) (α : Fin 3) (l l' : Fin (highDimNumTerms α)) :
    let c1 := fig1VqlsCircuit n gsV α l l'
    let c2 := fig2VqlsCircuit n gsV gsUb j α l l'
    let V := QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary gsV).toLinearMap
    let Ub := QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary gsUb).toLinearMap
    let ψ₁ := QuantumInformation.elemCircuitUnitary c1
      (QuantumInformation.ket (fun _ : Fin (n + 2) ↦ false))
    let ψ₂ := QuantumInformation.elemCircuitUnitary c2
      (QuantumInformation.ket (fun _ : Fin (n + 2) ↦ false))
    ⟪ψ₁, QuantumInformation.pauliZLinearIsometryEquiv 0 ψ₁⟫_ℂ =
        vqlsBeta V (oneDimLcuUnitary n α) l l' ∧
      ⟪ψ₂, QuantumInformation.pauliZLinearIsometryEquiv 0 ψ₂⟫_ℂ =
        vqlsDelta V Ub (oneDimLcuUnitary n α) j l l' ∧
      QuantumInformation.elemCountH c1 ≤ 6 + QuantumInformation.elemCountH gsV ∧
      QuantumInformation.elemCountZ c1 = QuantumInformation.elemCountZ gsV ∧
      QuantumInformation.elemCountX c1 + QuantumInformation.elemCountCX c1 +
          QuantumInformation.elemCountToffoli c1 ≤
        2400 * n + 206 +
          (QuantumInformation.elemCountX gsV + QuantumInformation.elemCountCX gsV +
            QuantumInformation.elemCountToffoli gsV) ∧
      QuantumInformation.elemCountH c2 ≤
        6 + QuantumInformation.elemCountH gsV + 2 * QuantumInformation.elemCountH gsUb ∧
      QuantumInformation.elemCountZ c2 =
        QuantumInformation.elemCountZ gsV + 2 * QuantumInformation.elemCountZ gsUb ∧
      QuantumInformation.elemCountX c2 + QuantumInformation.elemCountCX c2 +
          QuantumInformation.elemCountToffoli c2 ≤
        2400 * n + 207 +
          (QuantumInformation.elemCountX gsV + QuantumInformation.elemCountCX gsV +
            QuantumInformation.elemCountToffoli gsV) +
          2 * (QuantumInformation.elemCountX gsUb + QuantumInformation.elemCountCX gsUb +
            QuantumInformation.elemCountToffoli gsUb) := by
  intro c1 c2 V Ub ψ₁ ψ₂
  have hn : 1 ≤ n := by have := j.isLt; omega
  obtain ⟨hlH, hlZ, hlX, hlL⟩ := vqlsLcuCtrlBody_counts n α l
  obtain ⟨hl'H, hl'Z, hl'X, hl'L⟩ := vqlsLcuCtrlBody_counts n α l'
  have hsl := QuantumInformation.elemCount_sum_eq_length (vqlsLcuCtrlBody n α l)
  have hsl' := QuantumInformation.elemCount_sum_eq_length (vqlsLcuCtrlBody n α l')
  have h1H : QuantumInformation.elemCountH c1 = 4 + QuantumInformation.elemCountH gsV := by
    simp [c1, fig1VqlsCircuit_def, hlH, hl'H]; omega
  have h1Z : QuantumInformation.elemCountZ c1 = QuantumInformation.elemCountZ gsV := by
    simp [c1, fig1VqlsCircuit_def, hlZ, hl'Z]
  have h1XCT : QuantumInformation.elemCountX c1 + QuantumInformation.elemCountCX c1 +
      QuantumInformation.elemCountToffoli c1 ≤
      2400 * n + 206 + (QuantumInformation.elemCountX gsV + QuantumInformation.elemCountCX gsV +
        QuantumInformation.elemCountToffoli gsV) := by
    simp only [c1, fig1VqlsCircuit_def, QuantumInformation.elemCountX_append,
      QuantumInformation.elemCountCX_append, QuantumInformation.elemCountToffoli_append,
      QuantumInformation.elemCountX_cons_h, QuantumInformation.elemCountX_cons_x,
      QuantumInformation.elemCountX_nil, QuantumInformation.elemCountCX_cons_h,
      QuantumInformation.elemCountCX_cons_x, QuantumInformation.elemCountCX_nil,
      QuantumInformation.elemCountToffoli_cons_h, QuantumInformation.elemCountToffoli_cons_x,
      QuantumInformation.elemCountToffoli_nil, QuantumInformation.elemCountX_embedElemCircuit,
      QuantumInformation.elemCountCX_embedElemCircuit,
      QuantumInformation.elemCountToffoli_embedElemCircuit, QuantumInformation.elemCountX_reverse,
      QuantumInformation.elemCountCX_reverse, QuantumInformation.elemCountToffoli_reverse]
    omega
  have h2H : QuantumInformation.elemCountH c2 =
      4 + QuantumInformation.elemCountH gsV + 2 * QuantumInformation.elemCountH gsUb := by
    simp [c2, fig2VqlsCircuit_def, hlH, hl'H]; omega
  have h2Z : QuantumInformation.elemCountZ c2 =
      QuantumInformation.elemCountZ gsV + 2 * QuantumInformation.elemCountZ gsUb := by
    simp [c2, fig2VqlsCircuit_def, hlZ, hl'Z]; omega
  have h2XCT : QuantumInformation.elemCountX c2 + QuantumInformation.elemCountCX c2 +
      QuantumInformation.elemCountToffoli c2 ≤
      2400 * n + 207 + (QuantumInformation.elemCountX gsV + QuantumInformation.elemCountCX gsV +
        QuantumInformation.elemCountToffoli gsV) +
      2 * (QuantumInformation.elemCountX gsUb + QuantumInformation.elemCountCX gsUb +
        QuantumInformation.elemCountToffoli gsUb) := by
    simp only [c2, fig2VqlsCircuit_def, QuantumInformation.elemCountX_append,
      QuantumInformation.elemCountCX_append, QuantumInformation.elemCountToffoli_append,
      QuantumInformation.elemCountX_cons_h, QuantumInformation.elemCountX_cons_x,
      QuantumInformation.elemCountX_cons_toffoli, QuantumInformation.elemCountX_nil,
      QuantumInformation.elemCountCX_cons_h, QuantumInformation.elemCountCX_cons_x,
      QuantumInformation.elemCountCX_cons_toffoli, QuantumInformation.elemCountCX_nil,
      QuantumInformation.elemCountToffoli_cons_h, QuantumInformation.elemCountToffoli_cons_x,
      QuantumInformation.elemCountToffoli_cons_toffoli, QuantumInformation.elemCountToffoli_nil,
      QuantumInformation.elemCountX_embedElemCircuit,
      QuantumInformation.elemCountCX_embedElemCircuit,
      QuantumInformation.elemCountToffoli_embedElemCircuit, QuantumInformation.elemCountX_reverse,
      QuantumInformation.elemCountCX_reverse, QuantumInformation.elemCountToffoli_reverse]
    omega
  exact ⟨(fig1VqlsCircuit_expectation hn gsV α l l').1,
    (fig2VqlsCircuit_expectation gsV gsUb j α l l').1,
    by omega, h1Z, h1XCT, by omega, h2Z, h2XCT⟩

/-! ### 3. Comparison with Existing Dirichlet LCU (Section 6.3) -/

/-- Printed LCU expression from Eq. `explicit_khar`:
$2I^{\otimes n} + \frac{1}{2} S_n + \frac{1}{2} S_n^\dagger + \frac{1}{2} S_n C_n(Z) +
\frac{1}{2} C_n(Z) S_n^\dagger$. -/
noncomputable def kharaziLcuExpr (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (2 : ℂ) • pauliI n + (1 / 2 : ℂ) • incMat n + (1 / 2 : ℂ) • decMat n +
    (1 / 2 : ℂ) • (incMat n * ckzMat n) + (1 / 2 : ℂ) • (ckzMat n * decMat n)
theorem kharaziLcuExpr_def (n : ℕ) : kharaziLcuExpr n =
    (2 : ℂ) • pauliI n + (1 / 2 : ℂ) • incMat n + (1 / 2 : ℂ) • decMat n +
      (1 / 2 : ℂ) • (incMat n * ckzMat n) + (1 / 2 : ℂ) • (ckzMat n * decMat n) := by rfl

/-- Sign-repaired Kharazi et al. LCU for $+A_{n,1}$ (negating the diagonal $+2$ to $-2$). -/
noncomputable def kharaziRepairedLcuExpr (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (-2 : ℂ) • pauliI n + (1 / 2 : ℂ) • incMat n + (1 / 2 : ℂ) • decMat n +
    (1 / 2 : ℂ) • (incMat n * ckzMat n) + (1 / 2 : ℂ) • (ckzMat n * decMat n)
theorem kharaziRepairedLcuExpr_def (n : ℕ) : kharaziRepairedLcuExpr n =
    (-2 : ℂ) • pauliI n + (1 / 2 : ℂ) • incMat n + (1 / 2 : ℂ) • decMat n +
      (1 / 2 : ℂ) • (incMat n * ckzMat n) + (1 / 2 : ℂ) • (ckzMat n * decMat n) := by rfl

/-- Sign-repaired Kharazi et al. LCU for $-A_{n,1}$ (negating the four off-diagonal terms). -/
noncomputable def kharaziRepairedNegLcuExpr (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (2 : ℂ) • pauliI n - (1 / 2 : ℂ) • incMat n - (1 / 2 : ℂ) • decMat n -
    (1 / 2 : ℂ) • (incMat n * ckzMat n) - (1 / 2 : ℂ) • (ckzMat n * decMat n)
theorem kharaziRepairedNegLcuExpr_def (n : ℕ) : kharaziRepairedNegLcuExpr n =
    (2 : ℂ) • pauliI n - (1 / 2 : ℂ) • incMat n - (1 / 2 : ℂ) • decMat n -
      (1 / 2 : ℂ) • (incMat n * ckzMat n) - (1 / 2 : ℂ) • (ckzMat n * decMat n) := by rfl

private lemma incMat_mul_ckzMat_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    (incMat n * ckzMat n) i j =
      (if i.1 = (j.1 + 1) % 2 ^ n then 1 else 0) * (if j.1 + 1 = 2 ^ n then -1 else 1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [incMat_apply, ckzMat_apply]
  · intro k _ hkj; rw [ckzMat_apply, ite_eq_right hkj, mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private lemma ckzMat_mul_decMat_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    (ckzMat n * decMat n) i j =
      (if i.1 + 1 = 2 ^ n then -1 else 1) * (if j.1 = (i.1 + 1) % 2 ^ n then 1 else 0) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [ckzMat_apply, decMat_apply]
  · intro k _ hki; rw [ckzMat_apply, ite_eq_right hki.symm, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Exact evaluation of `kharaziRepairedLcuExpr n = A_dir n` for $n \ge 1$. -/
theorem kharaziRepairedLcuExpr_eq_A_dir {n : ℕ} (hn : 1 ≤ n) :
    kharaziRepairedLcuExpr n = A_dir n := by
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  ext i j
  have hi := i.isLt; have hj := j.isLt
  rw [kharaziRepairedLcuExpr_def, A_dir_apply, Matrix.poissonTridiag_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliI_apply, incMat_apply,
    decMat_apply, incMat_mul_ckzMat_apply, ckzMat_mul_decMat_apply]
  by_cases hij : i = j
  · subst hij
    have hne1 : i.1 ≠ (i.1 + 1) % 2 ^ n := by
      by_cases hil : i.1 + 1 = 2 ^ n
      · rw [hil, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [ite_true, hne1, ite_false, show ¬(i.1 + 1 = i.1 ∨ i.1 + 1 = i.1) by omega]
    norm_num
  · have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have hinc : (i.1 = (j.1 + 1) % 2 ^ n) ↔
        (j.1 + 1 = i.1 ∨ (j.1 + 1 = 2 ^ n ∧ i.1 = 0)) := by
      by_cases hjl : j.1 + 1 = 2 ^ n
      · rw [hjl, Nat.mod_self]; constructor <;> intro h <;> omega
      · rw [Nat.mod_eq_of_lt (by omega)]; constructor <;> intro h <;> omega
    have hdec : (j.1 = (i.1 + 1) % 2 ^ n) ↔
        (i.1 + 1 = j.1 ∨ (i.1 + 1 = 2 ^ n ∧ j.1 = 0)) := by
      by_cases hil : i.1 + 1 = 2 ^ n
      · rw [hil, Nat.mod_self]; constructor <;> intro h <;> omega
      · rw [Nat.mod_eq_of_lt (by omega)]; constructor <;> intro h <;> omega
    simp only [hij, hij', ite_false, hinc, hdec]
    split_ifs <;> first | omega | norm_num

/-- Exact evaluation of `kharaziRepairedNegLcuExpr n = -A_dir n` for $n \ge 1$. -/
theorem kharaziRepairedNegLcuExpr_eq_neg_A_dir {n : ℕ} (hn : 1 ≤ n) :
    kharaziRepairedNegLcuExpr n = -A_dir n := by
  rw [← kharaziRepairedLcuExpr_eq_A_dir hn, kharaziRepairedNegLcuExpr_def,
    kharaziRepairedLcuExpr_def]
  ext i j; simp; ring

/-- Eq. `explicit_khar` evaluates to $A_{n,1} + 4 I^{\otimes n}$ for all $n \ge 1$. -/
theorem kharaziLcuExpr_eq_four_add_A_dir {n : ℕ} (hn : 1 ≤ n) :
    kharaziLcuExpr n = (4 : ℂ) • pauliI n + A_dir n := by
  rw [← kharaziRepairedLcuExpr_eq_A_dir hn, kharaziLcuExpr_def, kharaziRepairedLcuExpr_def]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliI_apply]
  by_cases hij : i = j <;> simp [hij]; ring

/-- Refutation of the printed equality `kharaziLcuExpr 1 = A_dir 1` in Eq. `explicit_khar`. -/
theorem kharaziLcuExpr_ne_A_dir : kharaziLcuExpr 1 ≠ A_dir 1 := by
  intro h; have h00 := congrFun (congrFun h 0) 0
  rw [kharaziLcuExpr_eq_four_add_A_dir le_rfl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    pauliI_apply, ite_eq_left rfl, mul_one] at h00
  have hzero : (4 : ℂ) = 0 := by linear_combination h00
  norm_num at hzero

/-- Refutation of `kharaziLcuExpr 1 = -A_dir 1` (off-diagonal $(0,1)$ entries are $+1 \ne -1$). -/
theorem kharaziLcuExpr_ne_neg_A_dir : kharaziLcuExpr 1 ≠ -A_dir 1 := by
  intro h; have h01 := congrFun (congrFun h 0) 1
  rw [kharaziLcuExpr_eq_four_add_A_dir le_rfl, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, pauliI_apply, ite_eq_right (by decide), mul_zero, zero_add,
    A_dir_apply, Matrix.poissonTridiag_apply] at h01
  norm_num at h01

/-- Concrete `GateCostWeights` witness satisfying Barenco Lemma 7.4, Gidney, and Shende--Markov. -/
def standardGateCostWeights : GateCostWeights where
  costH := 1; costZ := 1; costX := 1; costCNOT := 1; costToffoli := 6
  costCtrlSn := fun n ↦ (n + 1) * 6; costCkz := fun k ↦ 2 * 1 + 8 * (k - 5) * 6

/-- Joint non-vacuity verification for `standardGateCostWeights`. -/
theorem standardGateCostWeights_nonvacuous :
    (∀ k ≥ 5, standardGateCostWeights.costCkz k =
      2 * standardGateCostWeights.costH + 8 * (k - 5) * standardGateCostWeights.costToffoli) ∧
      (∀ n, standardGateCostWeights.costCtrlSn n ≥ (n + 1) * standardGateCostWeights.costToffoli) ∧
      standardGateCostWeights.costToffoli ≥ standardGateCostWeights.costCNOT :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ le_rfl, by decide⟩

/-- Total Kharazi et al. VQLS gate cost $G_1 = 24|C(0; S_n)| + 12|C_{n+1}(Z)|$ (Eq. `K_cost`). -/
def kharaziTotalCost (G : GateCostWeights) (n : ℕ) : ℕ :=
  24 * G.costCtrlSn n + 12 * G.costCkz (n + 1)
theorem kharaziTotalCost_def (G : GateCostWeights) (n : ℕ) :
    kharaziTotalCost G n = 24 * G.costCtrlSn n + 12 * G.costCkz (n + 1) := by rfl

/-- Total paper Dirichlet VQLS gate cost
$G_2 = 12|C(0; S_n)| + 6(n + 3)|CNOT| + 12(n - 1)|T_3| + 6|C_n(Z)|$ (Eq. `M_cost`). -/
def paperTotalCost (G : GateCostWeights) (n : ℕ) : ℕ :=
  12 * G.costCtrlSn n + 6 * (n + 3) * G.costCNOT + 12 * (n - 1) * G.costToffoli + 6 * G.costCkz n
theorem paperTotalCost_def (G : GateCostWeights) (n : ℕ) : paperTotalCost G n =
    12 * G.costCtrlSn n + 6 * (n + 3) * G.costCNOT + 12 * (n - 1) * G.costToffoli +
      6 * G.costCkz n := by rfl

/-- Symbolic excess gate-count polynomial from Eq. `C_D`:
$12|C(0; S_n)| + 12(3n - 11)|T_3| - 6(n + 3)|CNOT| + 12|H|$. -/
def kharaziExcessFormula (G : GateCostWeights) (n : ℕ) : ℤ :=
  12 * (G.costCtrlSn n : ℤ) + 12 * (3 * (n : ℤ) - 11) * G.costToffoli -
    6 * ((n : ℤ) + 3) * G.costCNOT + 12 * G.costH
theorem kharaziExcessFormula_def (G : GateCostWeights) (n : ℕ) : kharaziExcessFormula G n =
    12 * (G.costCtrlSn n : ℤ) + 12 * (3 * (n : ℤ) - 11) * G.costToffoli -
      6 * ((n : ℤ) + 3) * G.costCNOT + 12 * G.costH := by rfl

/-- Exact excess gate count $G_1 - G_2$ (Eq. `C_D`) under Barenco Lemma 7.4 for $n \ge 5$. -/
theorem kharazi_sub_paper_cost_eq (G : GateCostWeights)
    (hCkz : ∀ k ≥ 5, G.costCkz k = 2 * G.costH + 8 * (k - 5) * G.costToffoli)
    {n : ℕ} (hn : 5 ≤ n) :
    (kharaziTotalCost G n : ℤ) - paperTotalCost G n = kharaziExcessFormula G n := by
  rw [kharaziTotalCost_def, paperTotalCost_def, kharaziExcessFormula_def,
    hCkz (n + 1) (by omega), hCkz n hn, show n + 1 - 5 = n - 4 by omega]
  have h1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  have h4 : ((n - 4 : ℕ) : ℤ) = n - 4 := by omega
  have h5 : ((n - 5 : ℕ) : ℤ) = n - 5 := by omega
  push_cast; rw [h1, h4, h5]; ring

/-- Lower bound on the symbolic Eq. `C_D` excess formula for all $n \ge 4$. -/
theorem kharaziExcessFormula_ge {G : GateCostWeights} {n : ℕ} (hn : 4 ≤ n)
    (hGidney : G.costCtrlSn n ≥ (n + 1) * G.costToffoli)
    (hShende : G.costToffoli ≥ G.costCNOT) :
    kharaziExcessFormula G n ≥ (42 * (n : ℤ) - 138) * G.costToffoli ∧
      kharaziExcessFormula G n ≥ (n : ℤ) * G.costToffoli := by
  rw [kharaziExcessFormula_def]
  have hG : (G.costCtrlSn n : ℤ) ≥ ((n : ℤ) + 1) * G.costToffoli := by exact_mod_cast hGidney
  have hS : (G.costToffoli : ℤ) ≥ G.costCNOT := by exact_mod_cast hShende
  have hH : (0 : ℤ) ≤ G.costH := Nat.cast_nonneg _
  have hT : (0 : ℤ) ≤ G.costToffoli := Nat.cast_nonneg _
  have hN : (4 : ℤ) ≤ n := by exact_mod_cast hn
  have h1 : 12 * (G.costCtrlSn n : ℤ) ≥ 12 * (((n : ℤ) + 1) * G.costToffoli) := by nlinarith
  have h2 : 6 * ((n : ℤ) + 3) * G.costCNOT ≤ 6 * ((n : ℤ) + 3) * G.costToffoli :=
    mul_le_mul_of_nonneg_left hS (by omega)
  have hge : kharaziExcessFormula G n ≥ (42 * (n : ℤ) - 138) * G.costToffoli := by
    rw [kharaziExcessFormula_def]; linarith
  exact ⟨hge, (mul_le_mul_of_nonneg_right (by omega) hT).trans hge⟩

/-- Quadratic VQLS Toffoli advantage: $G_1 - G_2 \ge (42n - 138)|T_3| \ge n|T_3|$ and
$n(G_1 - G_2) \ge n^2|T_3|$ across the $n$ coordinate axes for $n \ge 5$. -/
theorem kharazi_sub_paper_cost_ge (G : GateCostWeights)
    (hCkz : ∀ k ≥ 5, G.costCkz k = 2 * G.costH + 8 * (k - 5) * G.costToffoli)
    {n : ℕ} (hn : 5 ≤ n) (hGidney : G.costCtrlSn n ≥ (n + 1) * G.costToffoli)
    (hShende : G.costToffoli ≥ G.costCNOT) :
    kharaziTotalCost G n ≥ paperTotalCost G n + (42 * n - 138) * G.costToffoli ∧
      kharaziTotalCost G n ≥ paperTotalCost G n + n * G.costToffoli ∧
      n * (kharaziTotalCost G n - paperTotalCost G n) ≥ n ^ 2 * G.costToffoli := by
  have heq := kharazi_sub_paper_cost_eq G hCkz hn
  have hform := kharaziExcessFormula_ge (by omega : 4 ≤ n) hGidney hShende
  have h1z : (kharaziTotalCost G n : ℤ) - paperTotalCost G n ≥
      (42 * (n : ℤ) - 138) * G.costToffoli := heq ▸ hform.1
  have h2z : (kharaziTotalCost G n : ℤ) - paperTotalCost G n ≥ (n : ℤ) * G.costToffoli :=
    heq ▸ hform.2
  have hsub42 : ((42 * n - 138 : ℕ) : ℤ) = 42 * (n : ℤ) - 138 := by omega
  have h1 : kharaziTotalCost G n ≥ paperTotalCost G n + (42 * n - 138) * G.costToffoli := by
    zify; rw [hsub42]; linarith
  have h2 : kharaziTotalCost G n ≥ paperTotalCost G n + n * G.costToffoli := by zify; linarith
  have h3 : n * (kharaziTotalCost G n - paperTotalCost G n) ≥ n ^ 2 * G.costToffoli := by
    have hdiff : kharaziTotalCost G n - paperTotalCost G n ≥ n * G.costToffoli := by omega
    calc n ^ 2 * G.costToffoli = n * (n * G.costToffoli) := by ring
      _ ≤ n * (kharaziTotalCost G n - paperTotalCost G n) := Nat.mul_le_mul_left n hdiff
  exact ⟨h1, h2, h3⟩

end Papers.arxiv_2601_06370
