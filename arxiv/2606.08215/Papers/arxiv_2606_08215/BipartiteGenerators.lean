module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Korbelář, Jiří Tolar, "Structure
   of Clifford groups of composite finite quantum systems", arXiv:2606.08215 (v1),
   https://arxiv.org/abs/2606.08215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08215.CliffordQuotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bipartite Symplectic Generators and Splitting Phases

This module formalizes the first half of Section 4 of `arXiv:2606.08215v1`:
* The five generating symplectic elements $\alpha, \beta, \alpha', \beta', \gamma \in
  \mathrm{Sp}_{[n, m]}$ (`spAlpha`, `spBeta`, `spAlpha'`, `spBeta'`, `spGamma`);
* Proposition 4.2 (`bipartite_basic_relations`): algebraic relations among the five generators;
* Lemma 4.1 (`BipartiteParams`, `extractBipartitePhases`): extracting the 20 unitary phases
  characterizing the action of a splitting $\Omega : \mathrm{Sp}_{[n, m]} \to^*
  \overline{\mathcal{C}}_{[n, m]}$ on the four bipartite Weyl generators;
* Lemma 4.3 (`bipartite_basic_phases`) and Lemma 4.4 (`bipartite_automorphisms`): elimination
  of cross-subsystem phases and formulas for $\Omega_{\beta^2}$ and $\Omega_{\beta'^2}$.

All results in this module are proved unconditionally under standard Lean axioms.

## Source correspondence

* `arXiv:2606.08215v1`, Section 4 (lines 468–807): generators $\alpha, \beta, \alpha', \beta',
  \gamma$, Lemma 4.1 (`\label{first_form}`), Proposition 4.2 (`\label{basic relations}`),
  Lemma 4.3 (`\label{basic}`), and Lemma 4.4 (`\label{automorphisms}`). (This module uses
  `J2` from `SymplecticMonoid.lean`, matching Definition 2.3 and Lemma 4.1; see `README.md`
  for details on the line 532 display convention.)
-/

public section

namespace Papers.arxiv_2606_08215

open scoped Matrix

/-- Nonzero dimension instance for a bipartite dimension pair `![n, m]`. -/
scoped instance instNeZeroBipartite (n m : ℕ) [hn : NeZero n] [hm : NeZero m] (i : Fin 2) :
    NeZero ((![n, m] : Fin 2 → ℕ) i) := by
  fin_cases i
  · exact hn
  · exact hm

/-! ### Bipartite symplectic generators in `SMat ![n, m]` and `Sp ![n, m]` -/

/-- Upper triangular shear matrix $T_2 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
def T2Mat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1]]

/-- Nilpotent off-diagonal matrix $E_{12} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. -/
def E12Mat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![0, 0]]

theorem T2Mat_def : T2Mat = Matrix.of ![![1, 1], ![0, 1]] := by rfl
theorem E12Mat_def : E12Mat = Matrix.of ![![0, 1], ![0, 0]] := by rfl

@[simp] theorem T2Mat_zero_zero : T2Mat 0 0 = 1 := by rfl
@[simp] theorem T2Mat_zero_one : T2Mat 0 1 = 1 := by rfl
@[simp] theorem T2Mat_one_zero : T2Mat 1 0 = 0 := by rfl
@[simp] theorem T2Mat_one_one : T2Mat 1 1 = 1 := by rfl
@[simp] theorem E12Mat_zero_zero : E12Mat 0 0 = 0 := by rfl
@[simp] theorem E12Mat_zero_one : E12Mat 0 1 = 1 := by rfl
@[simp] theorem E12Mat_one_zero : E12Mat 1 0 = 0 := by rfl
@[simp] theorem E12Mat_one_one : E12Mat 1 1 = 0 := by rfl

private lemma T2Mat_symp : T2Matᵀ * J2 * T2Mat = J2 := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma J2_symp : J2ᵀ * J2 * J2 = J2 := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma E12Mat_mul_self : E12Mat * E12Mat = 0 := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma T2Mat_mul_E12Mat : T2Mat * E12Mat = E12Mat := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma E12Mat_mul_T2Mat : E12Mat * T2Mat = E12Mat := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma E12Mat_transpose_mul_J2_mul_E12Mat : E12Matᵀ * J2 * E12Mat = 0 := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma J2_mul_E12Mat_add : J2 * E12Mat + E12Matᵀ * J2 = 0 := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma E12Mat_transpose_mul_J2_add : E12Matᵀ * J2 + J2 * E12Mat = 0 := by
  rw [add_comm]; exact J2_mul_E12Mat_add

private lemma T2Mat_pow (k : ℕ) : T2Mat ^ k = Matrix.of ![![1, (k : ℤ)], ![0, 1]] := by
  induction k with
  | zero => ext α β; fin_cases α <;> fin_cases β <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext α β; fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Representative of $\alpha = \mathrm{diag}(T_2, I_2)$ in $\mathcal{S}_{[n, m]}$. -/
def smatAlpha (n m : ℕ) : SMat ![n, m] where
  blk i j := if i = 0 ∧ j = 0 then T2Mat else if i = j then 1 else 0

/-- Representative of $\beta = \mathrm{diag}(J_2, I_2)$ in $\mathcal{S}_{[n, m]}$. -/
def smatBeta (n m : ℕ) : SMat ![n, m] where
  blk i j := if i = 0 ∧ j = 0 then J2 else if i = j then 1 else 0

/-- Representative of $\alpha' = \mathrm{diag}(I_2, T_2)$ in $\mathcal{S}_{[n, m]}$. -/
def smatAlpha' (n m : ℕ) : SMat ![n, m] where
  blk i j := if i = 1 ∧ j = 1 then T2Mat else if i = j then 1 else 0

/-- Representative of $\beta' = \mathrm{diag}(I_2, J_2)$ in $\mathcal{S}_{[n, m]}$. -/
def smatBeta' (n m : ℕ) : SMat ![n, m] where
  blk i j := if i = 1 ∧ j = 1 then J2 else if i = j then 1 else 0

/-- Representative of $\gamma$ in $\mathcal{S}_{[n, m]}$ with off-diagonal blocks $E_{12}$. -/
def smatGamma (n m : ℕ) : SMat ![n, m] where
  blk i j := if i = j then 1 else E12Mat

@[simp] theorem smatAlpha_blk (n m : ℕ) (i j : Fin 2) :
    (smatAlpha n m).blk i j = if i = 0 ∧ j = 0 then T2Mat else if i = j then 1 else 0 := by rfl
@[simp] theorem smatBeta_blk (n m : ℕ) (i j : Fin 2) :
    (smatBeta n m).blk i j = if i = 0 ∧ j = 0 then J2 else if i = j then 1 else 0 := by rfl
@[simp] theorem smatAlpha'_blk (n m : ℕ) (i j : Fin 2) :
    (smatAlpha' n m).blk i j = if i = 1 ∧ j = 1 then T2Mat else if i = j then 1 else 0 := by rfl
@[simp] theorem smatBeta'_blk (n m : ℕ) (i j : Fin 2) :
    (smatBeta' n m).blk i j = if i = 1 ∧ j = 1 then J2 else if i = j then 1 else 0 := by rfl
@[simp] theorem smatGamma_blk (n m : ℕ) (i j : Fin 2) :
    (smatGamma n m).blk i j = if i = j then 1 else E12Mat := by rfl

private lemma smat_symp_of_eq {n m : ℕ} (A : SMat ![n, m])
    (h : A.adjoint * SMat.J ![n, m] * A = SMat.J ![n, m]) :
    (A.adjoint * SMat.J ![n, m] * A).Congruent (SMat.J ![n, m]) := by
  rw [h]; exact SMat.congruent_refl _

private lemma smat_diag0_symp (n m : ℕ) [NeZero n] [NeZero m]
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Mᵀ * J2 * M = J2) :
    let A : SMat ![n, m] := ⟨fun i j ↦ if i = 0 ∧ j = 0 then M else if i = j then 1 else 0⟩
    (A.adjoint * SMat.J ![n, m] * A).Congruent (SMat.J ![n, m]) :=
  smat_symp_of_eq _ (SMat.ext fun i l ↦ by
    fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_two, hM])

private lemma smat_diag1_symp (n m : ℕ) [NeZero n] [NeZero m]
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Mᵀ * J2 * M = J2) :
    let A : SMat ![n, m] := ⟨fun i j ↦ if i = 1 ∧ j = 1 then M else if i = j then 1 else 0⟩
    (A.adjoint * SMat.J ![n, m] * A).Congruent (SMat.J ![n, m]) :=
  smat_symp_of_eq _ (SMat.ext fun i l ↦ by
    fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_two, hM])

/-- Symplectic congruence for `smatAlpha n m`. -/
theorem smatAlpha_symp (n m : ℕ) [NeZero n] [NeZero m] :
    ((smatAlpha n m).adjoint * SMat.J ![n, m] * smatAlpha n m).Congruent (SMat.J ![n, m]) :=
  smat_diag0_symp n m T2Mat_symp

/-- Symplectic congruence for `smatBeta n m`. -/
theorem smatBeta_symp (n m : ℕ) [NeZero n] [NeZero m] :
    ((smatBeta n m).adjoint * SMat.J ![n, m] * smatBeta n m).Congruent (SMat.J ![n, m]) :=
  smat_diag0_symp n m J2_symp

/-- Symplectic congruence for `smatAlpha' n m`. -/
theorem smatAlpha'_symp (n m : ℕ) [NeZero n] [NeZero m] :
    ((smatAlpha' n m).adjoint * SMat.J ![n, m] * smatAlpha' n m).Congruent (SMat.J ![n, m]) :=
  smat_diag1_symp n m T2Mat_symp

/-- Symplectic congruence for `smatBeta' n m`. -/
theorem smatBeta'_symp (n m : ℕ) [NeZero n] [NeZero m] :
    ((smatBeta' n m).adjoint * SMat.J ![n, m] * smatBeta' n m).Congruent (SMat.J ![n, m]) :=
  smat_diag1_symp n m J2_symp

/-- Symplectic congruence for `smatGamma n m`. -/
theorem smatGamma_symp (n m : ℕ) [NeZero n] [NeZero m] :
    ((smatGamma n m).adjoint * SMat.J ![n, m] * smatGamma n m).Congruent (SMat.J ![n, m]) :=
  smat_symp_of_eq _ (SMat.ext fun i l ↦ by
    fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_two,
      E12Mat_transpose_mul_J2_mul_E12Mat, J2_mul_E12Mat_add, E12Mat_transpose_mul_J2_add])

/-- Generator $\alpha \in \mathrm{Sp}_{[n, m]}$. -/
def spAlpha (n m : ℕ) [NeZero n] [NeZero m] : Sp ![n, m] :=
  Sp.mkOfSMat (smatAlpha n m) (smatAlpha_symp n m)

/-- Generator $\beta \in \mathrm{Sp}_{[n, m]}$. -/
def spBeta (n m : ℕ) [NeZero n] [NeZero m] : Sp ![n, m] :=
  Sp.mkOfSMat (smatBeta n m) (smatBeta_symp n m)

/-- Generator $\alpha' \in \mathrm{Sp}_{[n, m]}$. -/
def spAlpha' (n m : ℕ) [NeZero n] [NeZero m] : Sp ![n, m] :=
  Sp.mkOfSMat (smatAlpha' n m) (smatAlpha'_symp n m)

/-- Generator $\beta' \in \mathrm{Sp}_{[n, m]}$. -/
def spBeta' (n m : ℕ) [NeZero n] [NeZero m] : Sp ![n, m] :=
  Sp.mkOfSMat (smatBeta' n m) (smatBeta'_symp n m)

/-- Generator $\gamma \in \mathrm{Sp}_{[n, m]}$. -/
def spGamma (n m : ℕ) [NeZero n] [NeZero m] : Sp ![n, m] :=
  Sp.mkOfSMat (smatGamma n m) (smatGamma_symp n m)

theorem spAlpha_def (n m : ℕ) [NeZero n] [NeZero m] :
    spAlpha n m = Sp.mkOfSMat (smatAlpha n m) (smatAlpha_symp n m) := by rfl
theorem spBeta_def (n m : ℕ) [NeZero n] [NeZero m] :
    spBeta n m = Sp.mkOfSMat (smatBeta n m) (smatBeta_symp n m) := by rfl
theorem spAlpha'_def (n m : ℕ) [NeZero n] [NeZero m] :
    spAlpha' n m = Sp.mkOfSMat (smatAlpha' n m) (smatAlpha'_symp n m) := by rfl
theorem spBeta'_def (n m : ℕ) [NeZero n] [NeZero m] :
    spBeta' n m = Sp.mkOfSMat (smatBeta' n m) (smatBeta'_symp n m) := by rfl
theorem spGamma_def (n m : ℕ) [NeZero n] [NeZero m] :
    spGamma n m = Sp.mkOfSMat (smatGamma n m) (smatGamma_symp n m) := by rfl

/-! ### Proposition 4.2: algebraic relations in $\mathrm{Sp}_{[n, m]}$ -/

private lemma sp_mkOfSMat_pow {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A : SMat d)
    (hA : (A.adjoint * SMat.J d * A).Congruent (SMat.J d)) (t : ℕ) :
    (Sp.mkOfSMat A hA) ^ t =
      Sp.mkOfSMat (A ^ t) (by
        induction t with
        | zero => rw [pow_zero]; exact SMat.one_symp d
        | succ t ih => rw [pow_succ]; exact SMat.mul_symp ih hA) := by
  induction t with
  | zero => simp [pow_zero]
  | succ t ih => simp only [pow_succ, ih, Sp.mkOfSMat_mul]

private lemma sp_mkOfSMat_comm_of_eq {n m : ℕ} [NeZero n] [NeZero m] {A B : SMat ![n, m]}
    (hA : (A.adjoint * SMat.J ![n, m] * A).Congruent (SMat.J ![n, m]))
    (hB : (B.adjoint * SMat.J ![n, m] * B).Congruent (SMat.J ![n, m])) (h : A * B = B * A) :
    Sp.mkOfSMat A hA * Sp.mkOfSMat B hB = Sp.mkOfSMat B hB * Sp.mkOfSMat A hA := by
  rw [Sp.mkOfSMat_mul, Sp.mkOfSMat_mul, Sp.mkOfSMat_eq_iff, h]; exact SMat.congruent_refl _

private lemma sp_mkOfSMat_eq_one_of_eq {n m : ℕ} [NeZero n] [NeZero m] {A : SMat ![n, m]}
    (hA : (A.adjoint * SMat.J ![n, m] * A).Congruent (SMat.J ![n, m])) (h : A = 1) :
    Sp.mkOfSMat A hA = 1 := by
  rw [← Sp.mkOfSMat_one (SMat.one_symp ![n, m]), Sp.mkOfSMat_eq_iff, h]; exact SMat.congruent_refl _

private lemma smat_diag0_comm_diag1 (n m : ℕ) [NeZero n] [NeZero m]
    (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    (⟨fun i j ↦ if i = 0 ∧ j = 0 then M else if i = j then 1 else 0⟩ : SMat ![n, m]) *
        ⟨fun i j ↦ if i = 1 ∧ j = 1 then N else if i = j then 1 else 0⟩ =
      ⟨fun i j ↦ if i = 1 ∧ j = 1 then N else if i = j then 1 else 0⟩ *
        ⟨fun i j ↦ if i = 0 ∧ j = 0 then M else if i = j then 1 else 0⟩ :=
  SMat.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [SMat.mul_blk, Fin.sum_univ_two]

private lemma smatAlpha_pow (n m : ℕ) [NeZero n] [NeZero m] (t : ℕ) :
    smatAlpha n m ^ t =
      ⟨fun i j ↦ if i = 0 ∧ j = 0 then T2Mat ^ t else if i = j then 1 else 0⟩ := by
  induction t with
  | zero => exact SMat.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  | succ t ih => rw [pow_succ, ih]; exact SMat.ext fun i j ↦ (by
      fin_cases i <;> fin_cases j <;> simp [SMat.mul_blk, Fin.sum_univ_two, pow_succ])

private lemma smatAlpha'_pow (n m : ℕ) [NeZero n] [NeZero m] (t : ℕ) :
    smatAlpha' n m ^ t =
      ⟨fun i j ↦ if i = 1 ∧ j = 1 then T2Mat ^ t else if i = j then 1 else 0⟩ := by
  induction t with
  | zero => exact SMat.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  | succ t ih => rw [pow_succ, ih]; exact SMat.ext fun i j ↦ (by
      fin_cases i <;> fin_cases j <;> simp [SMat.mul_blk, Fin.sum_univ_two, pow_succ])

private lemma smatGamma_pow (n m : ℕ) [NeZero n] [NeZero m] (t : ℕ) :
    smatGamma n m ^ t = ⟨fun i j ↦ if i = j then 1 else (t : ℤ) • E12Mat⟩ := by
  induction t with
  | zero => exact SMat.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  | succ t ih => rw [pow_succ, ih]; exact SMat.ext fun i j ↦ (by fin_cases i <;> fin_cases j <;>
      simp [SMat.mul_blk, Fin.sum_univ_two, mul_assoc, E12Mat_mul_self, add_smul, add_comm])

private lemma smatBeta_sq (n m : ℕ) [NeZero n] [NeZero m] :
    smatBeta n m ^ 2 = ⟨fun i j ↦ if i = 0 ∧ j = 0 then (-1 : Matrix (Fin 2) (Fin 2) ℤ)
      else if i = j then 1 else 0⟩ := by
  rw [sq]; exact SMat.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [SMat.mul_blk, Fin.sum_univ_two, J2_mul_J2]

private lemma smatBeta'_sq (n m : ℕ) [NeZero n] [NeZero m] :
    smatBeta' n m ^ 2 = ⟨fun i j ↦ if i = 1 ∧ j = 1 then (-1 : Matrix (Fin 2) (Fin 2) ℤ)
      else if i = j then 1 else 0⟩ := by
  rw [sq]; exact SMat.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [SMat.mul_blk, Fin.sum_univ_two, J2_mul_J2]

private lemma mul_sq_eq_one_comm {G : Type*} [Group G] {a b : G} (h : (a * b) ^ 2 = 1) :
    (b * a) ^ 2 = 1 := by
  have h1 := congrArg (fun x ↦ a⁻¹ * x * a) h
  simp only [sq, mul_assoc, inv_mul_cancel_left, mul_one, inv_mul_cancel] at h1
  simpa only [sq, mul_assoc] using h1

/-- Proposition 4.2 (`\label{basic relations}`): algebraic relations among $\alpha, \beta,
\alpha', \beta', \gamma \in \mathrm{Sp}_{[n, m]}$. -/
theorem bipartite_basic_relations (n m : ℕ) [NeZero n] [NeZero m] :
    (spAlpha n m * spAlpha' n m = spAlpha' n m * spAlpha n m ∧
      spBeta n m * spBeta' n m = spBeta' n m * spBeta n m ∧
      spAlpha n m * spBeta' n m = spBeta' n m * spAlpha n m ∧
      spBeta n m * spAlpha' n m = spAlpha' n m * spBeta n m) ∧
    (spGamma n m ^ Nat.gcd n m = 1 ∧
      spAlpha n m ^ n = 1 ∧
      spAlpha' n m ^ m = 1 ∧
      spBeta n m ^ 4 = 1 ∧
      spBeta' n m ^ 4 = 1) ∧
    (spAlpha n m * spBeta n m ^ 2 = spBeta n m ^ 2 * spAlpha n m ∧
      spAlpha' n m * spBeta' n m ^ 2 = spBeta' n m ^ 2 * spAlpha' n m) ∧
    ((spAlpha n m * spAlpha' n m) * spGamma n m = spGamma n m * (spAlpha n m * spAlpha' n m) ∧
      (spBeta n m ^ 2 * spGamma n m) ^ 2 = 1 ∧
      (spGamma n m * spBeta n m ^ 2) ^ 2 = 1 ∧
      (spBeta' n m ^ 2 * spGamma n m) ^ 2 = 1 ∧
      (spGamma n m * spBeta' n m ^ 2) ^ 2 = 1) := by
  have hAA' : spAlpha n m * spAlpha' n m = spAlpha' n m * spAlpha n m :=
    sp_mkOfSMat_comm_of_eq (smatAlpha_symp n m) (smatAlpha'_symp n m)
      (smat_diag0_comm_diag1 n m _ _)
  have hBB' : spBeta n m * spBeta' n m = spBeta' n m * spBeta n m :=
    sp_mkOfSMat_comm_of_eq (smatBeta_symp n m) (smatBeta'_symp n m)
      (smat_diag0_comm_diag1 n m _ _)
  have hAB' : spAlpha n m * spBeta' n m = spBeta' n m * spAlpha n m :=
    sp_mkOfSMat_comm_of_eq (smatAlpha_symp n m) (smatBeta'_symp n m)
      (smat_diag0_comm_diag1 n m _ _)
  have hBA' : spBeta n m * spAlpha' n m = spAlpha' n m * spBeta n m :=
    sp_mkOfSMat_comm_of_eq (smatBeta_symp n m) (smatAlpha'_symp n m)
      (smat_diag0_comm_diag1 n m _ _)
  have hG : spGamma n m ^ Nat.gcd n m = 1 := by
    rw [spGamma_def, sp_mkOfSMat_pow, ← Sp.mkOfSMat_one (SMat.one_symp ![n, m]),
      Sp.mkOfSMat_eq_iff, SMat.congruent_iff_gcd, smatGamma_pow]
    intro i j α β; fin_cases i <;> fin_cases j <;> simp [Nat.gcd_comm]
  have hA : spAlpha n m ^ n = 1 := by
    rw [spAlpha_def, sp_mkOfSMat_pow, ← Sp.mkOfSMat_one (SMat.one_symp ![n, m]),
      Sp.mkOfSMat_eq_iff, SMat.congruent_iff_gcd, smatAlpha_pow]
    intro i j α β; fin_cases i <;> fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, and_self, ↓reduceIte,
        SMat.one_blk, T2Mat_pow]; fin_cases α <;> fin_cases β <;> simp
    all_goals simp
  have hA' : spAlpha' n m ^ m = 1 := by
    rw [spAlpha'_def, sp_mkOfSMat_pow, ← Sp.mkOfSMat_one (SMat.one_symp ![n, m]),
      Sp.mkOfSMat_eq_iff, SMat.congruent_iff_gcd, smatAlpha'_pow]
    intro i j α β; fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp
    · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        and_self, ↓reduceIte, SMat.one_blk, T2Mat_pow]; fin_cases α <;> fin_cases β <;> simp
  have hB4 : spBeta n m ^ 4 = 1 := by
    rw [show spBeta n m ^ 4 = (spBeta n m ^ 2) ^ 2 from by rw [← pow_mul],
      spBeta_def, sp_mkOfSMat_pow, sq, Sp.mkOfSMat_mul]
    exact sp_mkOfSMat_eq_one_of_eq _ (by
      rw [smatBeta_sq]; exact SMat.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [SMat.mul_blk, Fin.sum_univ_two])
  have hB'4 : spBeta' n m ^ 4 = 1 := by
    rw [show spBeta' n m ^ 4 = (spBeta' n m ^ 2) ^ 2 from by rw [← pow_mul],
      spBeta'_def, sp_mkOfSMat_pow, sq, Sp.mkOfSMat_mul]
    exact sp_mkOfSMat_eq_one_of_eq _ (by
      rw [smatBeta'_sq]; exact SMat.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [SMat.mul_blk, Fin.sum_univ_two])
  have hAB2 : spAlpha n m * spBeta n m ^ 2 = spBeta n m ^ 2 * spAlpha n m := by
    rw [spAlpha_def, spBeta_def, sp_mkOfSMat_pow]
    exact sp_mkOfSMat_comm_of_eq _ _ (by
      rw [smatBeta_sq]; exact SMat.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [SMat.mul_blk, Fin.sum_univ_two])
  have hA'B'2 : spAlpha' n m * spBeta' n m ^ 2 = spBeta' n m ^ 2 * spAlpha' n m := by
    rw [spAlpha'_def, spBeta'_def, sp_mkOfSMat_pow]
    exact sp_mkOfSMat_comm_of_eq _ _ (by
      rw [smatBeta'_sq]; exact SMat.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [SMat.mul_blk, Fin.sum_univ_two])
  have hAA'G : (spAlpha n m * spAlpha' n m) * spGamma n m =
      spGamma n m * (spAlpha n m * spAlpha' n m) := by
    rw [spAlpha_def, spAlpha'_def, spGamma_def, Sp.mkOfSMat_mul]
    exact sp_mkOfSMat_comm_of_eq _ _ (SMat.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [SMat.mul_blk, Fin.sum_univ_two, T2Mat_mul_E12Mat, E12Mat_mul_T2Mat])
  have hB2G : (spBeta n m ^ 2 * spGamma n m) ^ 2 = 1 := by
    rw [spBeta_def, sp_mkOfSMat_pow, spGamma_def, Sp.mkOfSMat_mul, sq, Sp.mkOfSMat_mul]
    exact sp_mkOfSMat_eq_one_of_eq _ (by
      rw [smatBeta_sq]; exact SMat.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [SMat.mul_blk, Fin.sum_univ_two, E12Mat_mul_self])
  have hB'2G : (spBeta' n m ^ 2 * spGamma n m) ^ 2 = 1 := by
    rw [spBeta'_def, sp_mkOfSMat_pow, spGamma_def, Sp.mkOfSMat_mul, sq, Sp.mkOfSMat_mul]
    exact sp_mkOfSMat_eq_one_of_eq _ (by
      rw [smatBeta'_sq]; exact SMat.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [SMat.mul_blk, Fin.sum_univ_two, E12Mat_mul_self])
  exact ⟨⟨hAA', hBB', hAB', hBA'⟩, ⟨hG, hA, hA', hB4, hB'4⟩, ⟨hAB2, hA'B'2⟩,
    ⟨hAA'G, hB2G, mul_sq_eq_one_comm hB2G, hB'2G, mul_sq_eq_one_comm hB'2G⟩⟩

/-! ### Bipartite Weyl generators, action helpers, and Lemma 4.1 -/

/-- First-subsystem shift Weyl generator $P_n \otimes I_m$. -/
noncomputable def genP1 (n m : ℕ) [NeZero n] [NeZero m] :
    Matrix.unitaryGroup (MultiIdx ![n, m]) ℂ := weylOp ![n, m] ![1, 0] ![0, 0]

/-- First-subsystem phase Weyl generator $Q_n \otimes I_m$. -/
noncomputable def genQ1 (n m : ℕ) [NeZero n] [NeZero m] :
    Matrix.unitaryGroup (MultiIdx ![n, m]) ℂ := weylOp ![n, m] ![0, 0] ![1, 0]

/-- Second-subsystem shift Weyl generator $I_n \otimes P_m$. -/
noncomputable def genP2 (n m : ℕ) [NeZero n] [NeZero m] :
    Matrix.unitaryGroup (MultiIdx ![n, m]) ℂ := weylOp ![n, m] ![0, 1] ![0, 0]

/-- Second-subsystem phase Weyl generator $I_n \otimes Q_m$. -/
noncomputable def genQ2 (n m : ℕ) [NeZero n] [NeZero m] :
    Matrix.unitaryGroup (MultiIdx ![n, m]) ℂ := weylOp ![n, m] ![0, 0] ![0, 1]

theorem genP1_def (n m : ℕ) [NeZero n] [NeZero m] :
    genP1 n m = weylOp ![n, m] ![1, 0] ![0, 0] := by rfl
theorem genQ1_def (n m : ℕ) [NeZero n] [NeZero m] :
    genQ1 n m = weylOp ![n, m] ![0, 0] ![1, 0] := by rfl
theorem genP2_def (n m : ℕ) [NeZero n] [NeZero m] :
    genP2 n m = weylOp ![n, m] ![0, 1] ![0, 0] := by rfl
theorem genQ2_def (n m : ℕ) [NeZero n] [NeZero m] :
    genQ2 n m = weylOp ![n, m] ![0, 0] ![0, 1] := by rfl

/-- Scalar-multiple matrix formula `(scalarUnit ι z * U).1 = z.1 • U.1`. -/
theorem scalarUnit_mul_val {ι : Type*} [Fintype ι] [DecidableEq ι] (z : unitary ℂ)
    (U : Matrix.unitaryGroup ι ℂ) : (scalarUnit ι z * U).1 = z.1 • U.1 := by
  simp [Submonoid.coe_mul, scalarUnit_val]

/-- Phase uniqueness for unitary normal forms $\lambda W(a, b)$. -/
theorem scalarUnit_mul_weylOp_inj {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    {z₁ z₂ : unitary ℂ} {a b : Fin k → ℤ}
    (h : scalarUnit (MultiIdx d) z₁ * weylOp d a b =
      scalarUnit (MultiIdx d) z₂ * weylOp d a b) : z₁ = z₂ :=
  ((scalarUnit_mul_weylOp_eq_iff d z₁ z₂ a b a b).mp h).1

/-- Matrix-level phase uniqueness for unitary normal forms $\lambda \cdot W(a, b)$. -/
theorem smul_weylOp_val_inj {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    {z₁ z₂ : unitary ℂ} {a b : Fin k → ℤ}
    (h : z₁.1 • (weylOp d a b).1 = z₂.1 • (weylOp d a b).1) : z₁ = z₂ := by
  apply scalarUnit_mul_weylOp_inj d (a := a) (b := b)
  apply Subtype.ext
  simpa [scalarUnit_mul_val] using h

/-- Every automorphism in `projCliffordGroup d` is $\mathbb{C}$-linear on matrices. -/
theorem projClifford_smul {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    (φ : projCliffordGroup d) (c : ℂ) (X : Matrix (MultiIdx d) (MultiIdx d) ℂ) :
    φ.1 (c • X) = c • φ.1 X := by
  rcases (mem_projCliffordGroup_iff d φ.1).mp φ.2 with ⟨U, _, hU⟩
  rw [← hU]; simp [adUnit_apply]

/-- Inversion transport across a projective Clifford automorphism when $\varphi(U) = z V$. -/
theorem projClifford_apply_inv_of_eq {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    (φ : projCliffordGroup d) {U V : Matrix.unitaryGroup (MultiIdx d) ℂ} {z : unitary ℂ}
    (h : φ.1 U.1 = z.1 • V.1) : φ.1 (U⁻¹).1 = z⁻¹.1 • (V⁻¹).1 := by
  have hU : U.1 * (U⁻¹).1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  have hV : (V⁻¹).1 * V.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
  have hz : z⁻¹.1 * z.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
  have h1 : φ.1 U.1 * φ.1 (U⁻¹).1 = 1 := by rw [← map_mul, hU, map_one]
  calc
    φ.1 (U⁻¹).1 = 1 * φ.1 (U⁻¹).1 := (one_mul _).symm
    _ = ((z⁻¹.1 • (V⁻¹).1) * (z.1 • V.1)) * φ.1 (U⁻¹).1 := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hz, one_smul, hV]
    _ = (z⁻¹.1 • (V⁻¹).1) * (φ.1 U.1 * φ.1 (U⁻¹).1) := by rw [← h, mul_assoc]
    _ = z⁻¹.1 • (V⁻¹).1 := by rw [h1, mul_one]

/-- Power transport across a projective Clifford automorphism when $\varphi(U) = z V$. -/
theorem projClifford_apply_pow_of_eq {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    (φ : projCliffordGroup d) {U V : Matrix.unitaryGroup (MultiIdx d) ℂ} {z : unitary ℂ}
    (h : φ.1 U.1 = z.1 • V.1) (t : ℕ) : φ.1 (U ^ t).1 = (z ^ t).1 • (V ^ t).1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Submonoid.coe_mul, map_mul, ih, h, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Submonoid.coe_mul, ← Submonoid.coe_mul, ← pow_succ, ← pow_succ]

private lemma weylOp_mul_unit (d : Fin 2 → ℕ) [∀ i, NeZero (d i)]
    {a₁ b₁ a₂ b₂ a' b' : Fin 2 → ℤ} (h : ∀ i, a₂ i * b₁ i = 0)
    (ha : ∀ i, a₁ i + a₂ i = a' i) (hb : ∀ i, b₁ i + b₂ i = b' i) :
    weylOp d a₁ b₁ * weylOp d a₂ b₂ = weylOp d a' b' := by
  rw [weylOp_mul, show a₁ + a₂ = a' from funext ha, show b₁ + b₂ = b' from funext hb]
  have hph : (⟨∏ i, (omega (d i)) ^ (a₂ i * b₁ i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ : unitary ℂ) = 1 :=
    Subtype.ext (by simp [h])
  rw [hph, scalarUnit_one, one_mul]

private lemma weylOp_inv_unit (d : Fin 2 → ℕ) [∀ i, NeZero (d i)]
    {a b a' b' : Fin 2 → ℤ} (h : ∀ i, a i * b i = 0)
    (ha : ∀ i, -a i = a' i) (hb : ∀ i, -b i = b' i) : (weylOp d a b)⁻¹ = weylOp d a' b' := by
  rw [weylOp_inv, show -a = a' from funext ha, show -b = b' from funext hb]
  have hph : (⟨∏ i, (omega (d i)) ^ (a i * b i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ : unitary ℂ) = 1 :=
    Subtype.ext (by simp [h])
  rw [hph, scalarUnit_one, one_mul]

/-- Power formula `genP1 n m ^ t = weylOp ![n, m] ![(t : ℤ), 0] ![0, 0]`. -/
theorem genP1_pow (n m : ℕ) [NeZero n] [NeZero m] (t : ℕ) :
    genP1 n m ^ t = weylOp ![n, m] ![(t : ℤ), 0] ![0, 0] := by
  induction t with
  | zero =>
    rw [pow_zero, Nat.cast_zero, show (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 from by
      ext i; fin_cases i <;> simp, weylOp_zero]
  | succ t ih =>
    rw [pow_succ, ih, genP1_def]
    exact weylOp_mul_unit _ (fun i ↦ by fin_cases i <;> simp)
      (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)

/-- Power formula `genP2 n m ^ t = weylOp ![n, m] ![0, (t : ℤ)] ![0, 0]`. -/
theorem genP2_pow (n m : ℕ) [NeZero n] [NeZero m] (t : ℕ) :
    genP2 n m ^ t = weylOp ![n, m] ![0, (t : ℤ)] ![0, 0] := by
  induction t with
  | zero =>
    rw [pow_zero, Nat.cast_zero, show (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 from by
      ext i; fin_cases i <;> simp, weylOp_zero]
  | succ t ih =>
    rw [pow_succ, ih, genP2_def]
    exact weylOp_mul_unit _ (fun i ↦ by fin_cases i <;> simp)
      (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)

/-- Order identity `genP1 n m ^ n = 1`. -/
@[simp]
theorem genP1_pow_fst (n m : ℕ) [NeZero n] [NeZero m] : genP1 n m ^ n = 1 := by
  rw [genP1_pow, ← weylOp_zero ![n, m]]
  refine weylOp_congr _ (Fin.forall_fin_two.mpr ⟨?_, by simp⟩) (fun i ↦ by fin_cases i <;> simp)
  change ((n : ℤ) : ZMod n) = ((0 : ℤ) : ZMod n)
  rw [Int.cast_natCast, Int.cast_zero, ZMod.natCast_self]

/-- Order identity `genP2 n m ^ m = 1`. -/
@[simp]
theorem genP2_pow_snd (n m : ℕ) [NeZero n] [NeZero m] : genP2 n m ^ m = 1 := by
  rw [genP2_pow, ← weylOp_zero ![n, m]]
  refine weylOp_congr _ (Fin.forall_fin_two.mpr ⟨by simp, ?_⟩) (fun i ↦ by fin_cases i <;> simp)
  change ((m : ℤ) : ZMod m) = ((0 : ℤ) : ZMod m)
  rw [Int.cast_natCast, Int.cast_zero, ZMod.natCast_self]

/-- Normal-form product `(genP1 n m) ^ t * genQ1 n m = weylOp ![n, m] ![(t : ℤ), 0] ![1, 0]`. -/
theorem genP1_pow_mul_genQ1 (n m : ℕ) [NeZero n] [NeZero m] (t : ℕ) :
    genP1 n m ^ t * genQ1 n m = weylOp ![n, m] ![(t : ℤ), 0] ![1, 0] := by
  rw [genP1_pow, genQ1_def]
  exact weylOp_mul_unit _ (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)

/-- Normal-form product `genP1 n m * genQ1 n m = weylOp ![n, m] ![1, 0] ![1, 0]`. -/
theorem genP1_mul_genQ1 (n m : ℕ) [NeZero n] [NeZero m] :
    genP1 n m * genQ1 n m = weylOp ![n, m] ![1, 0] ![1, 0] := by
  simpa using genP1_pow_mul_genQ1 n m 1

/-- Normal-form product `genP2 n m * genQ2 n m = weylOp ![n, m] ![0, 1] ![0, 1]`. -/
theorem genP2_mul_genQ2 (n m : ℕ) [NeZero n] [NeZero m] :
    genP2 n m * genQ2 n m = weylOp ![n, m] ![0, 1] ![0, 1] := by
  rw [genP2_def, genQ2_def]
  exact weylOp_mul_unit _ (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)

/-- Normal-form product `genQ1 n m * genP2 n m ^ t = weylOp ![n, m] ![0, (t : ℤ)] ![1, 0]`. -/
theorem genQ1_mul_genP2_pow (n m : ℕ) [NeZero n] [NeZero m] (t : ℕ) :
    genQ1 n m * genP2 n m ^ t = weylOp ![n, m] ![0, (t : ℤ)] ![1, 0] := by
  rw [genQ1_def, genP2_pow]
  exact weylOp_mul_unit _ (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)

/-- Normal-form product `genP1 n m ^ t * genQ2 n m = weylOp ![n, m] ![(t : ℤ), 0] ![0, 1]`. -/
theorem genP1_pow_mul_genQ2 (n m : ℕ) [NeZero n] [NeZero m] (t : ℕ) :
    genP1 n m ^ t * genQ2 n m = weylOp ![n, m] ![(t : ℤ), 0] ![0, 1] := by
  rw [genP1_pow, genQ2_def]
  exact weylOp_mul_unit _ (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)

/-- Inverse normal form `(genP1 n m)⁻¹ = weylOp ![n, m] ![-1, 0] ![0, 0]`. -/
theorem genP1_inv (n m : ℕ) [NeZero n] [NeZero m] :
    (genP1 n m)⁻¹ = weylOp ![n, m] ![-1, 0] ![0, 0] := by
  rw [genP1_def]; exact weylOp_inv_unit _ (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)

/-- Inverse normal form `(genQ1 n m)⁻¹ = weylOp ![n, m] ![0, 0] ![-1, 0]`. -/
theorem genQ1_inv (n m : ℕ) [NeZero n] [NeZero m] :
    (genQ1 n m)⁻¹ = weylOp ![n, m] ![0, 0] ![-1, 0] := by
  rw [genQ1_def]; exact weylOp_inv_unit _ (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)

/-- Inverse normal form `(genP2 n m)⁻¹ = weylOp ![n, m] ![0, -1] ![0, 0]`. -/
theorem genP2_inv (n m : ℕ) [NeZero n] [NeZero m] :
    (genP2 n m)⁻¹ = weylOp ![n, m] ![0, -1] ![0, 0] := by
  rw [genP2_def]; exact weylOp_inv_unit _ (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)

/-- Inverse normal form `(genQ2 n m)⁻¹ = weylOp ![n, m] ![0, 0] ![0, -1]`. -/
theorem genQ2_inv (n m : ℕ) [NeZero n] [NeZero m] :
    (genQ2 n m)⁻¹ = weylOp ![n, m] ![0, 0] ![0, -1] := by
  rw [genQ2_def]; exact weylOp_inv_unit _ (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)

/-- Unitary phases extracted from a right splitting $\Omega$ of `projCliffordExtension ![n, m]`
via Lemma 4.1 (`\label{first_form}`). -/
structure BipartiteParams {n m : ℕ} [NeZero n] [NeZero m]
    (Ω : (projCliffordExtension ![n, m]).Splitting) where
  /-- Phase $\lambda_1$ in $\Omega_\alpha(P_n \otimes I_m) = \lambda_1 (P_n \otimes I_m)$. -/
  lam1 : unitary ℂ
  /-- Phase $\lambda_2$ in $\Omega_\alpha(Q_n \otimes I_m) = \lambda_2 (P_n Q_n \otimes I_m)$. -/
  lam2 : unitary ℂ
  /-- Phase $\lambda_3$ in $\Omega_\alpha(I_n \otimes P_m) = \lambda_3 (I_n \otimes P_m)$. -/
  lam3 : unitary ℂ
  /-- Phase $\lambda_4$ in $\Omega_\alpha(I_n \otimes Q_m) = \lambda_4 (I_n \otimes Q_m)$. -/
  lam4 : unitary ℂ
  /-- Phase $\lambda'_1$ in $\Omega_{\alpha'}(P_n \otimes I_m)$. -/
  lam'1 : unitary ℂ
  /-- Phase $\lambda'_2$ in $\Omega_{\alpha'}(Q_n \otimes I_m)$. -/
  lam'2 : unitary ℂ
  /-- Phase $\lambda'_3$ in $\Omega_{\alpha'}(I_n \otimes P_m)$. -/
  lam'3 : unitary ℂ
  /-- Phase $\lambda'_4$ in $\Omega_{\alpha'}(I_n \otimes Q_m)$. -/
  lam'4 : unitary ℂ
  /-- Phase $\mu_1$ in $\Omega_\beta(P_n \otimes I_m)$. -/
  mu1 : unitary ℂ
  /-- Phase $\mu_2$ in $\Omega_\beta(Q_n \otimes I_m)$. -/
  mu2 : unitary ℂ
  /-- Phase $\mu_3$ in $\Omega_\beta(I_n \otimes P_m)$. -/
  mu3 : unitary ℂ
  /-- Phase $\mu_4$ in $\Omega_\beta(I_n \otimes Q_m)$. -/
  mu4 : unitary ℂ
  /-- Phase $\mu'_1$ in $\Omega_{\beta'}(P_n \otimes I_m)$. -/
  mu'1 : unitary ℂ
  /-- Phase $\mu'_2$ in $\Omega_{\beta'}(Q_n \otimes I_m)$. -/
  mu'2 : unitary ℂ
  /-- Phase $\mu'_3$ in $\Omega_{\beta'}(I_n \otimes P_m)$. -/
  mu'3 : unitary ℂ
  /-- Phase $\mu'_4$ in $\Omega_{\beta'}(I_n \otimes Q_m)$. -/
  mu'4 : unitary ℂ
  /-- Phase $\nu_1$ in $\Omega_\gamma(P_n \otimes I_m)$. -/
  nu1 : unitary ℂ
  /-- Phase $\nu_2$ in $\Omega_\gamma(Q_n \otimes I_m)$. -/
  nu2 : unitary ℂ
  /-- Phase $\nu_3$ in $\Omega_\gamma(I_n \otimes P_m)$. -/
  nu3 : unitary ℂ
  /-- Phase $\nu_4$ in $\Omega_\gamma(I_n \otimes Q_m)$. -/
  nu4 : unitary ℂ
  alpha_P1 : (Ω (spAlpha n m)).1 (genP1 n m).1 = lam1.1 • (genP1 n m).1
  alpha_Q1 : (Ω (spAlpha n m)).1 (genQ1 n m).1 = lam2.1 • (genP1 n m * genQ1 n m).1
  alpha_P2 : (Ω (spAlpha n m)).1 (genP2 n m).1 = lam3.1 • (genP2 n m).1
  alpha_Q2 : (Ω (spAlpha n m)).1 (genQ2 n m).1 = lam4.1 • (genQ2 n m).1
  alpha'_P1 : (Ω (spAlpha' n m)).1 (genP1 n m).1 = lam'1.1 • (genP1 n m).1
  alpha'_Q1 : (Ω (spAlpha' n m)).1 (genQ1 n m).1 = lam'2.1 • (genQ1 n m).1
  alpha'_P2 : (Ω (spAlpha' n m)).1 (genP2 n m).1 = lam'3.1 • (genP2 n m).1
  alpha'_Q2 : (Ω (spAlpha' n m)).1 (genQ2 n m).1 = lam'4.1 • (genP2 n m * genQ2 n m).1
  beta_P1 : (Ω (spBeta n m)).1 (genP1 n m).1 = mu1.1 • ((genQ1 n m)⁻¹).1
  beta_Q1 : (Ω (spBeta n m)).1 (genQ1 n m).1 = mu2.1 • (genP1 n m).1
  beta_P2 : (Ω (spBeta n m)).1 (genP2 n m).1 = mu3.1 • (genP2 n m).1
  beta_Q2 : (Ω (spBeta n m)).1 (genQ2 n m).1 = mu4.1 • (genQ2 n m).1
  beta'_P1 : (Ω (spBeta' n m)).1 (genP1 n m).1 = mu'1.1 • (genP1 n m).1
  beta'_Q1 : (Ω (spBeta' n m)).1 (genQ1 n m).1 = mu'2.1 • (genQ1 n m).1
  beta'_P2 : (Ω (spBeta' n m)).1 (genP2 n m).1 = mu'3.1 • ((genQ2 n m)⁻¹).1
  beta'_Q2 : (Ω (spBeta' n m)).1 (genQ2 n m).1 = mu'4.1 • (genP2 n m).1
  gamma_P1 : (Ω (spGamma n m)).1 (genP1 n m).1 = nu1.1 • (genP1 n m).1
  gamma_Q1 : (Ω (spGamma n m)).1 (genQ1 n m).1 =
    nu2.1 • (genQ1 n m * genP2 n m ^ (m / Nat.gcd n m)).1
  gamma_P2 : (Ω (spGamma n m)).1 (genP2 n m).1 = nu3.1 • (genP2 n m).1
  gamma_Q2 : (Ω (spGamma n m)).1 (genQ2 n m).1 =
    nu4.1 • (genP1 n m ^ (n / Nat.gcd n m) * genQ2 n m).1

private lemma splitting_act_rep {n m : ℕ} [NeZero n] [NeZero m]
    (Ω : (projCliffordExtension ![n, m]).Splitting)
    {H : SMat ![n, m]} (hH : (H.adjoint * SMat.J ![n, m] * H).Congruent (SMat.J ![n, m]))
    (a b : Fin 2 → ℤ) :
    ∃ z : unitary ℂ,
      (Ω (Sp.mkOfSMat H hH)).1 (weylOp ![n, m] a b).1 =
        z.1 • (weylOp ![n, m] (H.actFst a b) (H.actSnd a b)).1 := by
  have hs : IsSympAction ![n, m] (Ω (Sp.mkOfSMat H hH)).1 (Sp.mkOfSMat H hH) := by
    have hr := Ω.rightHom_splitting (Sp.mkOfSMat H hH)
    rw [projCliffordExtension_rightHom] at hr
    exact (projCliffordToSp_eq_iff ![n, m] _ _).mp hr
  rw [isSympAction_def] at hs
  obtain ⟨z, hz⟩ := hs H (Sp.mkOfSMat_val H hH).symm a b
  exact ⟨z, by simpa [scalarUnit_mul_val] using hz⟩

private noncomputable def actPhase {n m : ℕ} [NeZero n] [NeZero m]
    (Ω : (projCliffordExtension ![n, m]).Splitting)
    {H : SMat ![n, m]} (hH : (H.adjoint * SMat.J ![n, m] * H).Congruent (SMat.J ![n, m]))
    (a b : Fin 2 → ℤ) : unitary ℂ :=
  (splitting_act_rep Ω hH a b).choose

private lemma actPhase_eq {n m : ℕ} [NeZero n] [NeZero m]
    (Ω : (projCliffordExtension ![n, m]).Splitting)
    {H : SMat ![n, m]} (hH : (H.adjoint * SMat.J ![n, m] * H).Congruent (SMat.J ![n, m]))
    {g : Sp ![n, m]} (hg : g = Sp.mkOfSMat H hH) {a b a' b' : Fin 2 → ℤ}
    (hact : H.actFst a b = a' ∧ H.actSnd a b = b')
    {U V : Matrix.unitaryGroup (MultiIdx ![n, m]) ℂ}
    (hU : U = weylOp ![n, m] a b) (hV : V = weylOp ![n, m] a' b') :
    (Ω g).1 U.1 = (actPhase Ω hH a b).1 • V.1 := by
  subst hg; subst hU; subst hV
  simpa [actPhase, hact.1, hact.2] using (splitting_act_rep Ω hH a b).choose_spec

private lemma ediv_z (k : ℕ) [NeZero k] : (k : ℤ) / (k : ℤ) = 1 :=
  Int.ediv_self (Nat.cast_ne_zero.mpr (NeZero.ne k))

private lemma smatAlpha_act (n m : ℕ) [NeZero n] [NeZero m] (a b : Fin 2 → ℤ) :
    (smatAlpha n m).actFst a b = ![a 0 + b 0, a 1] ∧ (smatAlpha n m).actSnd a b = ![b 0, b 1] :=
  ⟨by ext i; fin_cases i <;> simp [SMat.actFst_apply, Fin.sum_univ_two, ediv_z],
   by ext i; fin_cases i <;> simp [SMat.actSnd_apply, Fin.sum_univ_two, ediv_z]⟩

private lemma smatAlpha'_act (n m : ℕ) [NeZero n] [NeZero m] (a b : Fin 2 → ℤ) :
    (smatAlpha' n m).actFst a b = ![a 0, a 1 + b 1] ∧ (smatAlpha' n m).actSnd a b = ![b 0, b 1] :=
  ⟨by ext i; fin_cases i <;> simp [SMat.actFst_apply, Fin.sum_univ_two, ediv_z],
   by ext i; fin_cases i <;> simp [SMat.actSnd_apply, Fin.sum_univ_two, ediv_z]⟩

private lemma smatBeta_act (n m : ℕ) [NeZero n] [NeZero m] (a b : Fin 2 → ℤ) :
    (smatBeta n m).actFst a b = ![b 0, a 1] ∧ (smatBeta n m).actSnd a b = ![-a 0, b 1] :=
  ⟨by ext i; fin_cases i <;> simp [SMat.actFst_apply, Fin.sum_univ_two, ediv_z],
   by ext i; fin_cases i <;> simp [SMat.actSnd_apply, Fin.sum_univ_two, ediv_z]⟩

private lemma smatBeta'_act (n m : ℕ) [NeZero n] [NeZero m] (a b : Fin 2 → ℤ) :
    (smatBeta' n m).actFst a b = ![a 0, b 1] ∧ (smatBeta' n m).actSnd a b = ![b 0, -a 1] :=
  ⟨by ext i; fin_cases i <;> simp [SMat.actFst_apply, Fin.sum_univ_two, ediv_z],
   by ext i; fin_cases i <;> simp [SMat.actSnd_apply, Fin.sum_univ_two, ediv_z]⟩

private lemma smatGamma_act (n m : ℕ) [NeZero n] [NeZero m] (a b : Fin 2 → ℤ) :
    (smatGamma n m).actFst a b = ![a 0 + ((n / Nat.gcd n m : ℕ) : ℤ) * b 1,
        a 1 + ((m / Nat.gcd n m : ℕ) : ℤ) * b 0] ∧
      (smatGamma n m).actSnd a b = ![b 0, b 1] := by
  constructor
  · ext i; fin_cases i
    · simp [SMat.actFst_apply, Fin.sum_univ_two, ediv_z]
    · simp [SMat.actFst_apply, Fin.sum_univ_two, ediv_z, Nat.gcd_comm, add_comm]
  · ext i; fin_cases i <;> simp [SMat.actSnd_apply, Fin.sum_univ_two, ediv_z]

/-- Lemma 4.1 (`\label{first_form}`): extract the 20 unitary phases of `BipartiteParams Ω`
from any right splitting `Ω` of `projCliffordExtension ![n, m]`. -/
noncomputable def extractBipartitePhases {n m : ℕ} [NeZero n] [NeZero m]
    (Ω : (projCliffordExtension ![n, m]).Splitting) : BipartiteParams Ω where
  lam1 := actPhase Ω (smatAlpha_symp n m) ![1, 0] ![0, 0]
  lam2 := actPhase Ω (smatAlpha_symp n m) ![0, 0] ![1, 0]
  lam3 := actPhase Ω (smatAlpha_symp n m) ![0, 1] ![0, 0]
  lam4 := actPhase Ω (smatAlpha_symp n m) ![0, 0] ![0, 1]
  lam'1 := actPhase Ω (smatAlpha'_symp n m) ![1, 0] ![0, 0]
  lam'2 := actPhase Ω (smatAlpha'_symp n m) ![0, 0] ![1, 0]
  lam'3 := actPhase Ω (smatAlpha'_symp n m) ![0, 1] ![0, 0]
  lam'4 := actPhase Ω (smatAlpha'_symp n m) ![0, 0] ![0, 1]
  mu1 := actPhase Ω (smatBeta_symp n m) ![1, 0] ![0, 0]
  mu2 := actPhase Ω (smatBeta_symp n m) ![0, 0] ![1, 0]
  mu3 := actPhase Ω (smatBeta_symp n m) ![0, 1] ![0, 0]
  mu4 := actPhase Ω (smatBeta_symp n m) ![0, 0] ![0, 1]
  mu'1 := actPhase Ω (smatBeta'_symp n m) ![1, 0] ![0, 0]
  mu'2 := actPhase Ω (smatBeta'_symp n m) ![0, 0] ![1, 0]
  mu'3 := actPhase Ω (smatBeta'_symp n m) ![0, 1] ![0, 0]
  mu'4 := actPhase Ω (smatBeta'_symp n m) ![0, 0] ![0, 1]
  nu1 := actPhase Ω (smatGamma_symp n m) ![1, 0] ![0, 0]
  nu2 := actPhase Ω (smatGamma_symp n m) ![0, 0] ![1, 0]
  nu3 := actPhase Ω (smatGamma_symp n m) ![0, 1] ![0, 0]
  nu4 := actPhase Ω (smatGamma_symp n m) ![0, 0] ![0, 1]
  alpha_P1 := actPhase_eq Ω _ (spAlpha_def n m)
    (by simpa using smatAlpha_act n m ![1, 0] ![0, 0]) (genP1_def n m) (genP1_def n m)
  alpha_Q1 := actPhase_eq Ω _ (spAlpha_def n m)
    (by simpa using smatAlpha_act n m ![0, 0] ![1, 0]) (genQ1_def n m) (genP1_mul_genQ1 n m)
  alpha_P2 := actPhase_eq Ω _ (spAlpha_def n m)
    (by simpa using smatAlpha_act n m ![0, 1] ![0, 0]) (genP2_def n m) (genP2_def n m)
  alpha_Q2 := actPhase_eq Ω _ (spAlpha_def n m)
    (by simpa using smatAlpha_act n m ![0, 0] ![0, 1]) (genQ2_def n m) (genQ2_def n m)
  alpha'_P1 := actPhase_eq Ω _ (spAlpha'_def n m)
    (by simpa using smatAlpha'_act n m ![1, 0] ![0, 0]) (genP1_def n m) (genP1_def n m)
  alpha'_Q1 := actPhase_eq Ω _ (spAlpha'_def n m)
    (by simpa using smatAlpha'_act n m ![0, 0] ![1, 0]) (genQ1_def n m) (genQ1_def n m)
  alpha'_P2 := actPhase_eq Ω _ (spAlpha'_def n m)
    (by simpa using smatAlpha'_act n m ![0, 1] ![0, 0]) (genP2_def n m) (genP2_def n m)
  alpha'_Q2 := actPhase_eq Ω _ (spAlpha'_def n m)
    (by simpa using smatAlpha'_act n m ![0, 0] ![0, 1]) (genQ2_def n m) (genP2_mul_genQ2 n m)
  beta_P1 := actPhase_eq Ω _ (spBeta_def n m)
    (by simpa using smatBeta_act n m ![1, 0] ![0, 0]) (genP1_def n m) (genQ1_inv n m)
  beta_Q1 := actPhase_eq Ω _ (spBeta_def n m)
    (by simpa using smatBeta_act n m ![0, 0] ![1, 0]) (genQ1_def n m) (genP1_def n m)
  beta_P2 := actPhase_eq Ω _ (spBeta_def n m)
    (by simpa using smatBeta_act n m ![0, 1] ![0, 0]) (genP2_def n m) (genP2_def n m)
  beta_Q2 := actPhase_eq Ω _ (spBeta_def n m)
    (by simpa using smatBeta_act n m ![0, 0] ![0, 1]) (genQ2_def n m) (genQ2_def n m)
  beta'_P1 := actPhase_eq Ω _ (spBeta'_def n m)
    (by simpa using smatBeta'_act n m ![1, 0] ![0, 0]) (genP1_def n m) (genP1_def n m)
  beta'_Q1 := actPhase_eq Ω _ (spBeta'_def n m)
    (by simpa using smatBeta'_act n m ![0, 0] ![1, 0]) (genQ1_def n m) (genQ1_def n m)
  beta'_P2 := actPhase_eq Ω _ (spBeta'_def n m)
    (by simpa using smatBeta'_act n m ![0, 1] ![0, 0]) (genP2_def n m) (genQ2_inv n m)
  beta'_Q2 := actPhase_eq Ω _ (spBeta'_def n m)
    (by simpa using smatBeta'_act n m ![0, 0] ![0, 1]) (genQ2_def n m) (genP2_def n m)
  gamma_P1 := actPhase_eq Ω _ (spGamma_def n m)
    (by simpa using smatGamma_act n m ![1, 0] ![0, 0]) (genP1_def n m) (genP1_def n m)
  gamma_Q1 := actPhase_eq Ω _ (spGamma_def n m)
    (by simpa using smatGamma_act n m ![0, 0] ![1, 0]) (genQ1_def n m) (genQ1_mul_genP2_pow n m _)
  gamma_P2 := actPhase_eq Ω _ (spGamma_def n m)
    (by simpa using smatGamma_act n m ![0, 1] ![0, 0]) (genP2_def n m) (genP2_def n m)
  gamma_Q2 := actPhase_eq Ω _ (spGamma_def n m)
    (by simpa using smatGamma_act n m ![0, 0] ![0, 1]) (genQ2_def n m) (genP1_pow_mul_genQ2 n m _)

/-! ### Lemma 4.3 and Lemma 4.4: phase elimination and squared-rotation automorphisms -/

private lemma splitting_comm_eval {n m : ℕ} [NeZero n] [NeZero m]
    (Ω : (projCliffordExtension ![n, m]).Splitting) {g₁ g₂ : Sp ![n, m]}
    (hg : g₁ * g₂ = g₂ * g₁) (X : Matrix (MultiIdx ![n, m]) (MultiIdx ![n, m]) ℂ) :
    (Ω g₁).1 ((Ω g₂).1 X) = (Ω g₂).1 ((Ω g₁).1 X) := by
  have hΩ : Ω g₁ * Ω g₂ = Ω g₂ * Ω g₁ := by rw [← map_mul, hg, map_mul]
  exact congrArg (fun φ : projCliffordGroup ![n, m] ↦ φ.1 X) hΩ

private lemma comm_shear_phase_eq_one {n m : ℕ} [NeZero n] [NeZero m]
    (Ω : (projCliffordExtension ![n, m]).Splitting) {g₁ g₂ : Sp ![n, m]}
    (hg : g₁ * g₂ = g₂ * g₁) {U V : Matrix.unitaryGroup (MultiIdx ![n, m]) ℂ}
    {a b : Fin 2 → ℤ} (hUV : U * V = weylOp ![n, m] a b) {z₁ z₂ x : unitary ℂ}
    (h1 : (Ω g₁).1 V.1 = z₁.1 • (U * V).1)
    (h2U : (Ω g₂).1 U.1 = x.1 • U.1) (h2V : (Ω g₂).1 V.1 = z₂.1 • V.1) : x = 1 := by
  have hcomm := splitting_comm_eval Ω hg V.1
  have hL : (Ω g₁).1 ((Ω g₂).1 V.1) = (z₂ * z₁).1 • (weylOp ![n, m] a b).1 := by
    rw [h2V, projClifford_smul, h1, smul_smul, ← Submonoid.coe_mul, hUV]
  have hR : (Ω g₂).1 ((Ω g₁).1 V.1) = (z₁ * (x * z₂)).1 • (weylOp ![n, m] a b).1 := by
    rw [h1, projClifford_smul, Submonoid.coe_mul, map_mul, h2U, h2V, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_smul, ← Submonoid.coe_mul, ← Submonoid.coe_mul,
      ← Submonoid.coe_mul, mul_assoc, hUV]
  have heq := smul_weylOp_val_inj ![n, m] (hL.symm.trans (hcomm.trans hR))
  rw [mul_comm z₂ z₁, mul_comm x z₂, ← mul_assoc] at heq
  exact mul_left_cancel (heq.symm.trans (mul_one _).symm)

private lemma comm_swap_phase_eq {n m : ℕ} [NeZero n] [NeZero m]
    (Ω : (projCliffordExtension ![n, m]).Splitting) {g₁ g₂ : Sp ![n, m]}
    (hg : g₁ * g₂ = g₂ * g₁) {U V : Matrix.unitaryGroup (MultiIdx ![n, m]) ℂ}
    {a b : Fin 2 → ℤ} (hU : U = weylOp ![n, m] a b) {x y z : unitary ℂ}
    (h1 : (Ω g₁).1 V.1 = z.1 • U.1)
    (h2U : (Ω g₂).1 U.1 = x.1 • U.1) (h2V : (Ω g₂).1 V.1 = y.1 • V.1) : y = x := by
  have hcomm := splitting_comm_eval Ω hg V.1
  have hL : (Ω g₁).1 ((Ω g₂).1 V.1) = (y * z).1 • (weylOp ![n, m] a b).1 := by
    rw [h2V, projClifford_smul, h1, smul_smul, ← Submonoid.coe_mul, hU]
  have hR : (Ω g₂).1 ((Ω g₁).1 V.1) = (z * x).1 • (weylOp ![n, m] a b).1 := by
    rw [h1, projClifford_smul, h2U, smul_smul, ← Submonoid.coe_mul, hU]
  have heq := smul_weylOp_val_inj ![n, m] (hL.symm.trans (hcomm.trans hR))
  calc y = (y * z) * z⁻¹ := (mul_inv_cancel_right _ _).symm
  _ = (z * x) * z⁻¹ := by rw [heq]
  _ = x := by rw [mul_comm z x, mul_inv_cancel_right]

/-- Lemma 4.3 (`\label{basic}`): commuting generators force cross-subsystem phases to $1$. -/
theorem bipartite_basic_phases {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : (projCliffordExtension ![n, m]).Splitting} (p : BipartiteParams Ω) :
    (p.lam'1 = 1 ∧ p.lam3 = 1) ∧ (p.mu'1 = 1 ∧ p.lam4 = 1) ∧
    (p.mu3 = 1 ∧ p.lam'2 = 1) ∧ (p.mu'2 = 1 ∧ p.mu4 = 1) := by
  have hrel := bipartite_basic_relations n m
  have h1a : p.lam'1 = 1 := comm_shear_phase_eq_one Ω hrel.1.1 (genP1_mul_genQ1 n m)
    p.alpha_Q1 p.alpha'_P1 p.alpha'_Q1
  have h1b : p.lam3 = 1 := comm_shear_phase_eq_one Ω hrel.1.1.symm (genP2_mul_genQ2 n m)
    p.alpha'_Q2 p.alpha_P2 p.alpha_Q2
  have h2a : p.mu'1 = 1 := comm_shear_phase_eq_one Ω hrel.1.2.2.1 (genP1_mul_genQ1 n m)
    p.alpha_Q1 p.beta'_P1 p.beta'_Q1
  have h2b : p.lam4 = 1 := by
    have hcomm := splitting_comm_eval Ω hrel.1.2.2.1 (genP2 n m).1
    have hL : (Ω (spAlpha n m)).1 ((Ω (spBeta' n m)).1 (genP2 n m).1) =
        (p.mu'3 * p.lam4⁻¹).1 • (weylOp ![n, m] ![0, 0] ![0, -1]).1 := by
      rw [p.beta'_P2, projClifford_smul, projClifford_apply_inv_of_eq _ p.alpha_Q2,
        smul_smul, ← Submonoid.coe_mul, genQ2_inv]
    have hR : (Ω (spBeta' n m)).1 ((Ω (spAlpha n m)).1 (genP2 n m).1) =
        (p.lam3 * p.mu'3).1 • (weylOp ![n, m] ![0, 0] ![0, -1]).1 := by
      rw [p.alpha_P2, projClifford_smul, p.beta'_P2, smul_smul, ← Submonoid.coe_mul, genQ2_inv]
    have heq := smul_weylOp_val_inj ![n, m] (hL.symm.trans (hcomm.trans hR))
    rw [mul_comm p.lam3 p.mu'3] at heq
    exact inv_eq_one.mp ((mul_left_cancel heq).trans h1b)
  have h3a : p.mu3 = 1 := comm_shear_phase_eq_one Ω hrel.1.2.2.2.symm (genP2_mul_genQ2 n m)
    p.alpha'_Q2 p.beta_P2 p.beta_Q2
  have h3b : p.lam'2 = 1 := (comm_swap_phase_eq Ω hrel.1.2.2.2 (genP1_def n m)
    p.beta_Q1 p.alpha'_P1 p.alpha'_Q1).trans h1a
  have h4a : p.mu'2 = 1 := (comm_swap_phase_eq Ω hrel.1.2.1 (genP1_def n m)
    p.beta_Q1 p.beta'_P1 p.beta'_Q1).trans h2a
  have h4b : p.mu4 = 1 := (comm_swap_phase_eq Ω hrel.1.2.1.symm (genP2_def n m)
    p.beta'_Q2 p.beta_P2 p.beta_Q2).trans h3a
  exact ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩⟩

/-- Simplified generator actions on the opposite subsystem following from Lemma 4.3. -/
theorem bipartite_trivial_actions {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : (projCliffordExtension ![n, m]).Splitting} (p : BipartiteParams Ω) :
    ((Ω (spAlpha n m)).1 (genP2 n m).1 = (genP2 n m).1 ∧
      (Ω (spAlpha n m)).1 (genQ2 n m).1 = (genQ2 n m).1) ∧
    ((Ω (spAlpha' n m)).1 (genP1 n m).1 = (genP1 n m).1 ∧
      (Ω (spAlpha' n m)).1 (genQ1 n m).1 = (genQ1 n m).1) ∧
    ((Ω (spBeta n m)).1 (genP2 n m).1 = (genP2 n m).1 ∧
      (Ω (spBeta n m)).1 (genQ2 n m).1 = (genQ2 n m).1) ∧
    ((Ω (spBeta' n m)).1 (genP1 n m).1 = (genP1 n m).1 ∧
      (Ω (spBeta' n m)).1 (genQ1 n m).1 = (genQ1 n m).1) := by
  have hb := bipartite_basic_phases p
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [p.alpha_P2, hb.1.2, OneMemClass.coe_one, one_smul]
  · rw [p.alpha_Q2, hb.2.1.2, OneMemClass.coe_one, one_smul]
  · rw [p.alpha'_P1, hb.1.1, OneMemClass.coe_one, one_smul]
  · rw [p.alpha'_Q1, hb.2.2.1.2, OneMemClass.coe_one, one_smul]
  · rw [p.beta_P2, hb.2.2.1.1, OneMemClass.coe_one, one_smul]
  · rw [p.beta_Q2, hb.2.2.2.2, OneMemClass.coe_one, one_smul]
  · rw [p.beta'_P1, hb.2.1.1, OneMemClass.coe_one, one_smul]
  · rw [p.beta'_Q1, hb.2.2.2.1, OneMemClass.coe_one, one_smul]

/-- Lemma 4.4 (`\label{automorphisms}`): action formulas for $\Omega_{\beta^2}$ and
$\Omega_{\beta'^2}$ on the four bipartite Weyl generators. -/
theorem bipartite_automorphisms {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : (projCliffordExtension ![n, m]).Splitting} (p : BipartiteParams Ω) :
    ((Ω (spBeta n m ^ 2)).1 (genP1 n m).1 = (p.mu1 * p.mu2⁻¹).1 • ((genP1 n m)⁻¹).1 ∧
      (Ω (spBeta n m ^ 2)).1 (genQ1 n m).1 = (p.mu1 * p.mu2).1 • ((genQ1 n m)⁻¹).1 ∧
      (Ω (spBeta n m ^ 2)).1 (genP2 n m).1 = (genP2 n m).1 ∧
      (Ω (spBeta n m ^ 2)).1 (genQ2 n m).1 = (genQ2 n m).1) ∧
    ((Ω (spBeta' n m ^ 2)).1 (genP1 n m).1 = (genP1 n m).1 ∧
      (Ω (spBeta' n m ^ 2)).1 (genQ1 n m).1 = (genQ1 n m).1 ∧
      (Ω (spBeta' n m ^ 2)).1 (genP2 n m).1 = (p.mu'3 * p.mu'4⁻¹).1 • ((genP2 n m)⁻¹).1 ∧
      (Ω (spBeta' n m ^ 2)).1 (genQ2 n m).1 = (p.mu'3 * p.mu'4).1 • ((genQ2 n m)⁻¹).1) := by
  have ht := bipartite_trivial_actions p
  have hactB : ∀ X, (Ω (spBeta n m ^ 2)).1 X = (Ω (spBeta n m)).1 ((Ω (spBeta n m)).1 X) :=
    fun X ↦ by rw [sq, map_mul]; rfl
  have hactB' : ∀ X, (Ω (spBeta' n m ^ 2)).1 X = (Ω (spBeta' n m)).1 ((Ω (spBeta' n m)).1 X) :=
    fun X ↦ by rw [sq, map_mul]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hactB, p.beta_P1, projClifford_smul, projClifford_apply_inv_of_eq _ p.beta_Q1,
      smul_smul, ← Submonoid.coe_mul]
  · rw [hactB, p.beta_Q1, projClifford_smul, p.beta_P1, smul_smul, ← Submonoid.coe_mul,
      mul_comm p.mu2 p.mu1]
  · rw [hactB, ht.2.2.1.1, ht.2.2.1.1]
  · rw [hactB, ht.2.2.1.2, ht.2.2.1.2]
  · rw [hactB', ht.2.2.2.1, ht.2.2.2.1]
  · rw [hactB', ht.2.2.2.2, ht.2.2.2.2]
  · rw [hactB', p.beta'_P2, projClifford_smul, projClifford_apply_inv_of_eq _ p.beta'_Q2,
      smul_smul, ← Submonoid.coe_mul]
  · rw [hactB', p.beta'_Q2, projClifford_smul, p.beta'_P2, smul_smul, ← Submonoid.coe_mul,
      mul_comm p.mu'4 p.mu'3]

end Papers.arxiv_2606_08215
