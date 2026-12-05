module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayon Roy, Anupam Singh, "Surjectivity of
   Engel Maps over trace zero matrices in $\mathrm{M}_2(\mathcal{O})$", arXiv:2607.21171,
   https://arxiv.org/abs/2607.21171. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.KostantRallis
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2607_21171.Defs

import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Fibers of Cyclic Elements in $\mathfrak{sl}_2(k)$ under Engel Maps

This module formalizes the field-level fiber analysis of Engel word maps on $2 \times 2$ matrices
over a field $k$ of characteristic $\neq 2$: constructing explicit nilpotent and regular
semisimple preimages of the standard nilpotent element, proving trivial intersections of
centralizers and orthogonal complements on Engel fibers, classifying non-regular-semisimple cyclic
elements up to conjugacy, and proving that the second component of any higher Engel preimage of a
regular semisimple element must be regular semisimple.

## Main declarations

- `Papers.arxiv_2607_21171.engelFiber`: the fiber $E_m(g) = \{(x, y) \mid \bar e_m(x, y) = g\}$.
- `Papers.arxiv_2607_21171.nilpotentStd`, `Papers.arxiv_2607_21171.nilpotentStdSl`: the
  standard nilpotent matrix $N_1 = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$.
- `Papers.arxiv_2607_21171.isRegularSemisimpleField_iff_nodup_roots_algebraicClosure`:
  equivalence between regular semisimplicity and distinct roots of the characteristic
  polynomial in $\bar k$.
- `Papers.arxiv_2607_21171.prop_nilpotent_engel`: existence of a fiber pair
  $(\alpha_1, \alpha_2)$ in $E_m(N_1)$ with $\alpha_1$ nilpotent and $\alpha_2$ regular
  semisimple.
- `Papers.arxiv_2607_21171.remark_nilpotent_engel_sl`: trace-zero fiber pair in
  $\mathfrak{sl}_2(k)$ for $N_1$.
- `Papers.arxiv_2607_21171.lemma_fiber_one`: $Z(h_1) \cap Z(h_2) = \{0\}$ for any
  $(h_1, h_2) \in E_1(g)$ with $g \in \mathfrak{sl}_2(k)$ cyclic.
- `Papers.arxiv_2607_21171.lemma_fiber_ortho`: $Z(h) \cap Z(h)^\perp = \{0\}$ in
  $\mathfrak{sl}_2(k)$ for any regular semisimple $h \in \mathrm{M}_2(k)$.
- `Papers.arxiv_2607_21171.exists_conj_jordan_of_not_regular_semisimple`,
  `Papers.arxiv_2607_21171.exists_conj_nilpotent_std_of_sl_not_reg`,
  `Papers.arxiv_2607_21171.exists_fiber_nilpotent_regular_semisimple_of_cyclic_not_reg`:
  Jordan conjugacy and fiber preimages for cyclic non-regular-semisimple elements.
- `Papers.arxiv_2607_21171.prop_h2_regular_semisimple`: if $g \in \mathfrak{sl}_2(k)$ is regular
  semisimple and $g = \bar e_{m+1}(h_1, h_2)$ with $m \ge 1$, then $h_2$ is regular semisimple.
- `Papers.arxiv_2607_21171.remark_regular_semi_criterion_sl`: reduction of the first entry of
  $\bar e_{m+1}(g_1, g_2)$ to $\mathfrak{sl}_2(k)$.

## Source correspondence

- Section 3 (`fibers.tex`, `arXiv:2607.21171`):
  - Fiber definition $E_m(g)$ (lines 3–4): `engelFiber`, `mem_engelFiber_iff`.
  - Proposition  (lines 7–32): `prop_nilpotent_engel`.
  - Remark (lines 33–36): `remark_nilpotent_engel_sl`.
  - Lemma  (lines 38–48): `lemma_fiber_one`.
  - Lemma  (lines 49–57): `lemma_fiber_ortho`.
  - Proposition  (lines 93–133): `prop_h2_regular_semisimple`.
  - Remark  (lines 134–136):
    `remark_regular_semi_criterion_sl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_21171

open Matrix LieAlgebra.SpecialLinear

/-! ### Fibers and standard basis matrices -/

section FiberDefs

/-- The fiber $E_m(g) = \{(x, y) \in \mathrm{M}_2(k) \times \mathrm{M}_2(k) \mid
\bar e_m(x, y) = g\}$ of $g \in \mathfrak{sl}_2(k)$ under the $m$-th Engel map. -/
def engelFiber {k : Type*} [Field k] (m : ℕ) (g : sl (Fin 2) k) :
    Set (Matrix (Fin 2) (Fin 2) k × Matrix (Fin 2) (Fin 2) k) :=
  {p | engelMap m p.1 p.2 = g.1}

@[simp]
theorem mem_engelFiber_iff {k : Type*} [Field k] (m : ℕ) (g : sl (Fin 2) k)
    (p : Matrix (Fin 2) (Fin 2) k × Matrix (Fin 2) (Fin 2) k) :
    p ∈ engelFiber m g ↔ engelMap m p.1 p.2 = g.1 := by
  rfl

/-- The standard nilpotent $2 \times 2$ matrix
$N_1 = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. -/
def nilpotentStd (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.single (0 : Fin 2) 1 1

theorem nilpotentStd_def (R : Type*) [Zero R] [One R] :
    nilpotentStd R = Matrix.single (0 : Fin 2) 1 1 := by
  rfl

@[simp]
theorem nilpotentStd_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    nilpotentStd R i j = if (0 : Fin 2) = i ∧ (1 : Fin 2) = j then 1 else 0 := by
  rw [nilpotentStd_def, Matrix.single_apply]

@[simp]
theorem nilpotentStd_mul_self (R : Type*) [Semiring R] :
    nilpotentStd R * nilpotentStd R = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The standard nilpotent matrix $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ as an element
of $\mathfrak{sl}_2(R)$. -/
def nilpotentStdSl (R : Type*) [CommRing R] : sl (Fin 2) R :=
  LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1

@[simp]
theorem val_nilpotentStdSl (R : Type*) [CommRing R] :
    (nilpotentStdSl R : Matrix (Fin 2) (Fin 2) R) = nilpotentStd R := by
  rfl

/-- A matrix $g \in \mathrm{M}_n(k)$ over a field $k$ is regular semisimple iff its
characteristic polynomial has distinct roots in the algebraic closure $\bar k$. -/
theorem isRegularSemisimpleField_iff_nodup_roots_algebraicClosure
    {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n] (g : Matrix n n k) :
    IsRegularSemisimpleField g ↔
      (g.charpoly.map (algebraMap k (AlgebraicClosure k))).roots.Nodup := by
  have hne : g.charpoly.map (algebraMap k (AlgebraicClosure k)) ≠ 0 :=
    ((Matrix.charpoly_monic g).map (algebraMap k (AlgebraicClosure k))).ne_zero
  rw [Polynomial.nodup_roots_iff_of_splits hne (IsAlgClosed.splits _),
    Polynomial.separable_map, isRegularSemisimpleField_def]

/-- Over a local ring $\mathcal{A}$ with residue field $k$, a matrix
$g \in \mathrm{M}_n(\mathcal{A})$ is regular semisimple iff the characteristic polynomial of its
reduction $\bar g \in \mathrm{M}_n(k)$ has distinct roots in the algebraic closure $\bar k$. -/
theorem isRegularSemisimple_iff_nodup_roots_algebraicClosure
    {A : Type*} [CommRing A] [IsLocalRing A] {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix n n A) :
    IsRegularSemisimple g ↔
      ((g.map (IsLocalRing.residue A)).charpoly.map
        (algebraMap (IsLocalRing.ResidueField A)
          (AlgebraicClosure (IsLocalRing.ResidueField A)))).roots.Nodup := by
  rw [isRegularSemisimple_def, ← isRegularSemisimpleField_def]
  exact isRegularSemisimpleField_iff_nodup_roots_algebraicClosure (g.map (IsLocalRing.residue A))

end FiberDefs

/-! ### Private matrix helpers for $\mathrm{M}_2(k)$ -/

section MatrixHelpers

private def diagStd (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.single (0 : Fin 2) 0 1 - Matrix.single (1 : Fin 2) 1 1

private def lowerNilpotentStd (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.single (1 : Fin 2) 0 1

private theorem trace_diagStd {R : Type*} [CommRing R] :
    Matrix.trace (diagStd R) = 0 := by
  simp [diagStd, Matrix.trace, Matrix.diag, Matrix.single_apply]

private theorem det_diagStd {R : Type*} [CommRing R] :
    (diagStd R).det = -1 := by
  simp [diagStd, Matrix.det_fin_two]

private theorem trace_conj {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    Matrix.trace (P.1 * A * (P⁻¹ : Matrix.GeneralLinearGroup n R).1) = Matrix.trace A := by
  have hinv : (P⁻¹ : Matrix.GeneralLinearGroup n R).1 * P.1 = 1 := by
    change (P⁻¹ * P : Matrix.GeneralLinearGroup n R).1 = 1
    simp
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

private theorem det_conj {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    (P.1 * A * (P⁻¹ : Matrix.GeneralLinearGroup n R).1).det = A.det := by
  have hinv : (P⁻¹ : Matrix.GeneralLinearGroup n R).1 * P.1 = 1 := by
    change (P⁻¹ * P : Matrix.GeneralLinearGroup n R).1 = 1
    simp
  have hdet : (P⁻¹ : Matrix.GeneralLinearGroup n R).1.det * P.1.det = 1 := by
    rw [← Matrix.det_mul, hinv, Matrix.det_one]
  calc (P.1 * A * (P⁻¹ : Matrix.GeneralLinearGroup n R).1).det
      = P.1.det * A.det * (P⁻¹ : Matrix.GeneralLinearGroup n R).1.det := by
          rw [Matrix.det_mul, Matrix.det_mul]
    _ = A.det * ((P⁻¹ : Matrix.GeneralLinearGroup n R).1.det * P.1.det) := by ring
    _ = A.det := by rw [hdet, mul_one]

private def traceFreePart {k : Type*} [Field k] [NeZero (2 : k)]
    (h : Matrix (Fin 2) (Fin 2) k) : sl (Fin 2) k :=
  ⟨h - ((2 : k)⁻¹ * Matrix.trace h) • (1 : Matrix (Fin 2) (Fin 2) k), by
    have h2 : (2 : k) ≠ 0 := NeZero.ne 2
    change Matrix.trace (h - ((2 : k)⁻¹ * Matrix.trace h) • (1 : Matrix (Fin 2) (Fin 2) k)) = 0
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul]
    field_simp [h2]
    ring⟩

private theorem val_traceFreePart {k : Type*} [Field k] [NeZero (2 : k)]
    (h : Matrix (Fin 2) (Fin 2) k) :
    (traceFreePart h).1 = h - ((2 : k)⁻¹ * Matrix.trace h) • (1 : Matrix (Fin 2) (Fin 2) k) :=
  rfl

private theorem eq_traceFreePart_add_scalar {k : Type*} [Field k] [NeZero (2 : k)]
    (h : Matrix (Fin 2) (Fin 2) k) :
    h = (traceFreePart h).1 + ((2 : k)⁻¹ * Matrix.trace h) • (1 : Matrix (Fin 2) (Fin 2) k) := by
  rw [val_traceFreePart, sub_add_cancel]

private theorem four_mul_det_traceFreePart {k : Type*} [Field k] [NeZero (2 : k)]
    (h : Matrix (Fin 2) (Fin 2) k) :
    (4 : k) * (traceFreePart h).1.det = -(Matrix.trace h ^ 2 - 4 * h.det) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne 2
  rw [val_traceFreePart, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_true,
    zero_ne_one, one_ne_zero, ite_false, mul_one, mul_zero, sub_zero, Matrix.trace, Matrix.diag,
    Fin.sum_univ_two]
  field_simp [h2]
  ring

private theorem exists_linear_comb_of_comm_of_not_scalar {k : Type*} [Field k]
    {h Q : Matrix (Fin 2) (Fin 2) k}
    (hns : ∀ c : k, h ≠ c • (1 : Matrix (Fin 2) (Fin 2) k))
    (hcomm : Q * h = h * Q) :
    ∃ a b : k, Q = a • h + b • (1 : Matrix (Fin 2) (Fin 2) k) := by
  have hcyc : Module.End.IsCyclicEnd (Matrix.toLin' h) :=
    (isCyclicMatrixField_def h).mp ((isCyclicMatrixField_fin_two_iff_not_scalar h).mpr hns)
  have hcomm_lin : Commute (Matrix.toLin' h) (Matrix.toLin' Q) := by
    rw [Commute, SemiconjBy]
    change Matrix.toLin' h ∘ₗ Matrix.toLin' Q = Matrix.toLin' Q ∘ₗ Matrix.toLin' h
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hcomm]
  have hmem : Matrix.toLin' Q ∈ Algebra.adjoin k ({Matrix.toLin' h} : Set _) :=
    hcyc.commute_iff_mem_adjoin.mp hcomm_lin
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hp_mat : Polynomial.aeval h p = Q := by
    apply (Matrix.toLinAlgEquiv' (R := k) (n := Fin 2)).injective
    have haev := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := k) (n := Fin 2)) h p
    rw [← haev]
    exact hp
  set q : Polynomial k := p %ₘ h.charpoly
  have hchar_ne : h.charpoly ≠ 1 := by
    intro h1
    have hdeg := Matrix.charpoly_natDegree_eq_dim h
    rw [h1, Polynomial.natDegree_one, Fintype.card_fin] at hdeg
    omega
  have hq_deg : q.natDegree ≤ 1 := by
    have hlt : q.natDegree < h.charpoly.natDegree :=
      Polynomial.natDegree_modByMonic_lt p (Matrix.charpoly_monic h) hchar_ne
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hlt
    omega
  have hq_eq : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hq_deg
  have hQ_eq : Polynomial.aeval h q = Q := by
    have hdiv := Polynomial.modByMonic_add_div p h.charpoly
    have haev := congrArg (Polynomial.aeval h) hdiv
    rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero, hp_mat] at haev
    exact haev
  refine ⟨q.coeff 1, q.coeff 0, ?_⟩
  conv_lhs => rw [← hQ_eq, hq_eq]
  rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]

private theorem engelMap_nilpotentStd_diagStd {R : Type*} [CommRing R] (m : ℕ) :
    engelMap m (nilpotentStd R) (diagStd R) = (-2 : R) ^ m • nilpotentStd R := by
  have h1 : engelMap 1 (nilpotentStd R) (diagStd R) = (-2 : R) • nilpotentStd R := by
    rw [engelMap_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagStd, Matrix.mul_apply, Matrix.single_apply]; ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [engelMap_succ, ih, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← engelMap_one, h1,
      smul_smul, pow_succ]

end MatrixHelpers

/-! ### Nilpotent fiber construction -/

section NilpotentFiber

/-- There exist trace-zero matrices $\alpha_1, \alpha_2 \in \mathfrak{sl}_2(k)$ with
$\bar e_m(\alpha_1, \alpha_2) = N_1$, $\alpha_1^2 = 0$, and $\alpha_2$ regular semisimple. -/
theorem remark_nilpotent_engel_sl {k : Type*} [Field k] [NeZero (2 : k)] (m : ℕ) :
    ∃ α₁ α₂ : sl (Fin 2) k,
      engelMap m α₁.1 α₂.1 = (nilpotentStdSl k).1 ∧
      α₁.1 * α₁.1 = 0 ∧ IsRegularSemisimpleField α₂.1 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne 2
  have hneg2 : (-2 : k) ≠ 0 := neg_ne_zero.mpr h2
  have hpow : (-2 : k) ^ m ≠ 0 := pow_ne_zero m hneg2
  let c : k := ((-2 : k) ^ m)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hpow
  let Pmat : Matrix (Fin 2) (Fin 2) k := Matrix.diagonal ![c, (1 : k)]
  have hPdet : Pmat.det ≠ 0 := by
    simpa [Pmat, Matrix.det_fin_two] using hc
  let P : Matrix.GeneralLinearGroup (Fin 2) k :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hPdet
  have hP_val : P.1 = Pmat := rfl
  have hP_conj_nil : P.1 * nilpotentStd k * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 =
      c • nilpotentStd k := by
    have hmul : P.1 * nilpotentStd k = (c • nilpotentStd k) * P.1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hP_val, Pmat, Matrix.mul_apply]
    calc P.1 * nilpotentStd k * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1
        = (c • nilpotentStd k) * P.1 * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 := by
            rw [hmul]
      _ = (c • nilpotentStd k) * (P.1 * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1) := by
            rw [Matrix.mul_assoc]
      _ = c • nilpotentStd k := by
            have hPinv : P.1 * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 = 1 := by
              change (P * P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 = 1
              simp
            rw [hPinv, Matrix.mul_one]
  let α₁m : Matrix (Fin 2) (Fin 2) k :=
    P.1 * nilpotentStd k * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1
  let α₂m : Matrix (Fin 2) (Fin 2) k :=
    P.1 * diagStd k * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1
  have htr₁ : Matrix.trace α₁m = 0 := by
    rw [trace_conj]
    exact (nilpotentStdSl k).2
  have htr₂ : Matrix.trace α₂m = 0 := by
    rw [trace_conj, trace_diagStd]
  refine ⟨⟨α₁m, htr₁⟩, ⟨α₂m, htr₂⟩, ?_, ?_, ?_⟩
  · change engelMap m α₁m α₂m = nilpotentStd k
    rw [engelMap_conj, engelMap_nilpotentStd_diagStd, Matrix.mul_smul, Matrix.smul_mul,
      hP_conj_nil, smul_smul, mul_inv_cancel₀ hpow, one_smul]
  · change α₁m * α₁m = 0
    dsimp only [α₁m]
    rw [hP_conj_nil, Matrix.smul_mul, Matrix.mul_smul, nilpotentStd_mul_self,
      smul_zero, smul_zero]
  · change IsRegularSemisimpleField α₂m
    rw [isRegularSemisimpleField_conj, isRegularSemisimpleField_fin_two_iff,
      trace_diagStd, det_diagStd]
    have h4 : (4 : k) ≠ 0 := by
      have h4eq : (4 : k) = 2 * 2 := by norm_num
      rw [h4eq]
      exact mul_ne_zero h2 h2
    simpa using h4

/-- For the standard nilpotent element $N_1 = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ and
any $m \in \mathbb{N}$, there exists $(\alpha_1, \alpha_2) \in E_m(N_1)$ with $\alpha_1$
nilpotent ($\alpha_1^2 = 0$) and $\alpha_2$ regular semisimple. -/
theorem prop_nilpotent_engel {k : Type*} [Field k] [NeZero (2 : k)] (m : ℕ) :
    ∃ α₁ α₂ : Matrix (Fin 2) (Fin 2) k,
      (α₁, α₂) ∈ engelFiber m (nilpotentStdSl k) ∧
      IsNilpotent α₁ ∧ α₁ * α₁ = 0 ∧ IsRegularSemisimpleField α₂ := by
  obtain ⟨α₁, α₂, heng, hsq, hreg⟩ := remark_nilpotent_engel_sl (k := k) m
  exact ⟨α₁.1, α₂.1, heng, ⟨2, by simpa [sq] using hsq⟩, hsq, hreg⟩

end NilpotentFiber

/-! ### Centralizer intersections and orthogonality -/

section Centralizers

/-- If $g \in \mathfrak{sl}_2(k)$ is cyclic and $(h_1, h_2) \in E_1(g)$, then the centralizers
$Z(h_1)$ and $Z(h_2)$ in $\mathfrak{sl}_2(k)$ intersect trivially. -/
theorem lemma_fiber_one {k : Type*} [Field k] [NeZero (2 : k)]
    {g : sl (Fin 2) k} (hg : IsCyclicMatrixField g.1)
    {h₁ h₂ : Matrix (Fin 2) (Fin 2) k} (hh : (h₁, h₂) ∈ engelFiber 1 g) :
    ((Subalgebra.centralizer k ({h₁} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
        (Submodule.ofClass (sl (Fin 2) k)).subtype) ⊓
      ((Subalgebra.centralizer k ({h₂} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
        (Submodule.ofClass (sl (Fin 2) k)).subtype) = ⊥ := by
  have hg_ne : g.1 ≠ 0 := by
    have hns := (isCyclicMatrixField_fin_two_iff_not_scalar g.1).mp hg 0
    simpa using hns
  have hh₁_ns : ∀ c : k, h₁ ≠ c • (1 : Matrix (Fin 2) (Fin 2) k) := by
    intro c hc
    have h0 : engelMap 1 h₁ h₂ = 0 := by
      rw [hc]
      exact engelMap_scalar_left 0 c h₂
    exact hg_ne (hh.symm.trans h0)
  rw [Submodule.eq_bot_iff]
  intro Q hQ
  rcases hQ with ⟨hQ₁, hQ₂⟩
  change Q.1 ∈ Subalgebra.centralizer k ({h₁} : Set (Matrix (Fin 2) (Fin 2) k)) at hQ₁
  change Q.1 ∈ Subalgebra.centralizer k ({h₂} : Set (Matrix (Fin 2) (Fin 2) k)) at hQ₂
  rw [Subalgebra.mem_centralizer_iff] at hQ₁ hQ₂
  have hQ₁' : Q.1 * h₁ = h₁ * Q.1 := (hQ₁ h₁ rfl).symm
  have hQ₂' : Q.1 * h₂ = h₂ * Q.1 := (hQ₂ h₂ rfl).symm
  obtain ⟨a, b, hQeq⟩ := exists_linear_comb_of_comm_of_not_scalar hh₁_ns hQ₁'
  have ha_g : a • g.1 = 0 := by
    have hcomm : Q.1 * h₂ - h₂ * Q.1 = 0 := sub_eq_zero.mpr hQ₂'
    rw [hQeq] at hcomm
    have hexp :
        (a • h₁ + b • (1 : Matrix (Fin 2) (Fin 2) k)) * h₂ -
          h₂ * (a • h₁ + b • (1 : Matrix (Fin 2) (Fin 2) k)) =
        a • engelMap 1 h₁ h₂ := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        engelMap_one, smul_sub]
      abel
    rw [hexp, (mem_engelFiber_iff 1 g _).mp hh] at hcomm
    exact hcomm
  have ha : a = 0 := (smul_eq_zero.mp ha_g).resolve_right hg_ne
  have hQb : Q.1 = b • (1 : Matrix (Fin 2) (Fin 2) k) := by
    simpa [ha] using hQeq
  have htr : Matrix.trace Q.1 = 0 := Q.2
  rw [hQb, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
  have hb : b = 0 := by
    have hmul : (2 : k) * b = 0 := by simpa [nsmul_eq_mul, mul_comm] using htr
    exact (mul_eq_zero.mp hmul).resolve_left (NeZero.ne 2)
  ext : 1
  simp [hQb, hb]

/-- For any regular semisimple matrix $h \in \mathrm{M}_2(k)$, its centralizer $Z(h)$ in
$\mathfrak{sl}_2(k)$ intersects its orthogonal complement $Z(h)^\perp$ trivially. -/
theorem lemma_fiber_ortho {k : Type*} [Field k] [NeZero (2 : k)]
    {h : Matrix (Fin 2) (Fin 2) k} (hh : IsRegularSemisimpleField h) :
    ((Subalgebra.centralizer k ({h} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
        (Submodule.ofClass (sl (Fin 2) k)).subtype) ⊓
      (traceBilinFormSl (Fin 2) k).orthogonal
        ((Subalgebra.centralizer k ({h} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) k)).subtype) = ⊥ := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne 2
  have hns : ∀ c : k, h ≠ c • (1 : Matrix (Fin 2) (Fin 2) k) :=
    (isCyclicMatrixField_fin_two_iff_not_scalar h).mp
      (isCyclicMatrixField_of_isRegularSemisimple hh)
  let h₀ : sl (Fin 2) k := traceFreePart h
  have hh₀_mem :
      h₀ ∈ (Subalgebra.centralizer k ({h} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
        (Submodule.ofClass (sl (Fin 2) k)).subtype := by
    change h₀.1 ∈ Subalgebra.centralizer k ({h} : Set (Matrix (Fin 2) (Fin 2) k))
    rw [Subalgebra.mem_centralizer_iff]
    intro M hM
    rcases hM with rfl
    change M * (M - ((2 : k)⁻¹ * Matrix.trace M) • (1 : Matrix (Fin 2) (Fin 2) k)) =
      (M - ((2 : k)⁻¹ * Matrix.trace M) • (1 : Matrix (Fin 2) (Fin 2) k)) * M
    simp [mul_sub, sub_mul]
  have hh₀_det_ne : h₀.1.det ≠ 0 := by
    intro hdet0
    have hdisc := (isRegularSemisimpleField_fin_two_iff h).mp hh
    have h4 := four_mul_det_traceFreePart h
    change (4 : k) * h₀.1.det = -(Matrix.trace h ^ 2 - 4 * h.det) at h4
    rw [hdet0, mul_zero] at h4
    exact hdisc (neg_eq_zero.mp h4.symm)
  rw [Submodule.eq_bot_iff]
  intro Q hQ
  obtain ⟨hQc, hQo⟩ := Submodule.mem_inf.mp hQ
  change Q.1 ∈ Subalgebra.centralizer k ({h} : Set (Matrix (Fin 2) (Fin 2) k)) at hQc
  rw [Subalgebra.mem_centralizer_iff] at hQc
  have hQc' : Q.1 * h = h * Q.1 := (hQc h rfl).symm
  obtain ⟨a, b, hQeq⟩ := exists_linear_comb_of_comm_of_not_scalar hns hQc'
  set c : k := a * ((2 : k)⁻¹ * Matrix.trace h) + b
  have hQ_split : Q.1 = a • h₀.1 + c • (1 : Matrix (Fin 2) (Fin 2) k) := by
    rw [hQeq, eq_traceFreePart_add_scalar h, smul_add, smul_smul, add_assoc, ← add_smul]
  have hc : c = 0 := by
    have htr : Matrix.trace Q.1 = 0 := Q.2
    rw [hQ_split, Matrix.trace_add, Matrix.trace_smul, show Matrix.trace h₀.1 = 0 from h₀.2,
      smul_zero, zero_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
    have hmul : (2 : k) * c = 0 := by simpa [nsmul_eq_mul, mul_comm] using htr
    exact (mul_eq_zero.mp hmul).resolve_left h2
  have hQa : Q.1 = a • h₀.1 := by
    simpa [hc] using hQ_split
  have hQo' :
      (⟨Q.1, Q.2⟩ : sl (Fin 2) k) ∈
        (traceBilinFormSl (Fin 2) k).orthogonal
          ((Subalgebra.centralizer k
              ({h} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
            (Submodule.ofClass (sl (Fin 2) k)).subtype) :=
    hQo
  have horth : traceBilinFormSl (Fin 2) k h₀ ⟨Q.1, Q.2⟩ = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp hQo') h₀ hh₀_mem
  rw [traceBilinFormSl_apply] at horth
  change Matrix.trace (h₀.1 * Q.1) = 0 at horth
  rw [hQa, Matrix.mul_smul, Matrix.trace_smul,
    sl_sq_eq_neg_det_smul_one h₀, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at horth
  have htr_sq_ne : (2 : k) * (-h₀.1.det) ≠ 0 :=
    mul_ne_zero h2 (neg_ne_zero.mpr hh₀_det_ne)
  have ha : a = 0 := by
    have hmul : a * ((2 : k) * (-h₀.1.det)) = 0 := by
      simpa [nsmul_eq_mul, smul_eq_mul, mul_comm (2 : k)] using horth
    exact (mul_eq_zero.mp hmul).resolve_right htr_sq_ne
  ext : 1
  simp [hQa, ha]

end Centralizers

/-! ### Jordan conjugacy for cyclic non-regular-semisimple matrices -/

section JordanConjugacy

/-- Every cyclic non-regular-semisimple matrix $h \in \mathrm{M}_2(k)$ is
$\mathrm{GL}_2(k)$-conjugate to a Jordan block $\lambda I + N_1$. -/
theorem exists_conj_jordan_of_not_regular_semisimple {k : Type*} [Field k] [NeZero (2 : k)]
    {h : Matrix (Fin 2) (Fin 2) k}
    (hcyc : IsCyclicMatrixField h) (hnreg : ¬ IsRegularSemisimpleField h) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin 2) k) (lam : k),
      P.1 * h * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 =
        lam • (1 : Matrix (Fin 2) (Fin 2) k) + nilpotentStd k := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne 2
  have h4 : (4 : k) ≠ 0 := by
    have h4eq : (4 : k) = 2 * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2 h2
  let lam : k := (2 : k)⁻¹ * Matrix.trace h
  let N : sl (Fin 2) k := traceFreePart h
  have hdisc : Matrix.trace h ^ 2 - 4 * h.det = 0 := by
    by_contra hne
    exact hnreg ((isRegularSemisimpleField_fin_two_iff h).mpr hne)
  have hN_det : N.1.det = 0 := by
    have hmul := four_mul_det_traceFreePart h
    change (4 : k) * N.1.det = -(Matrix.trace h ^ 2 - 4 * h.det) at hmul
    rw [hdisc, neg_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left h4
  have hN_sq : N.1 * N.1 = 0 := by
    have hsq := sl_sq_eq_neg_det_smul_one N
    simpa [hN_det] using hsq
  have hN_ne : N.1 ≠ 0 := by
    intro h0
    have hsc : h = lam • (1 : Matrix (Fin 2) (Fin 2) k) := by
      have heq := eq_traceFreePart_add_scalar h
      simpa [N, lam, h0] using heq
    exact (isCyclicMatrixField_fin_two_iff_not_scalar h).mp hcyc lam hsc
  have hex : ∃ i₀ j₀ : Fin 2, N.1 i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hN_ne
    ext i j
    exact hall i j
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  let v : Fin 2 → k := Pi.single (M := fun _ => k) j₀ 1
  let u : Fin 2 → k := N.1 *ᵥ v
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hval : u i₀ = 0 := congr_fun hu0 i₀
    have hcalc : u i₀ = N.1 i₀ j₀ := by
      simp [u, v, Matrix.mulVec_single]
    exact hij₀ (hcalc.symm.trans hval)
  have hNu : N.1 *ᵥ u = 0 := by
    change N.1 *ᵥ (N.1 *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hN_sq, Matrix.zero_mulVec]
  let Q : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j => if j = 0 then u i else v i
  have hQ_det : Q.det ≠ 0 := by
    intro hdet0
    have hcol : ∃ c : k, u = c • v := by
      fin_cases j₀
      · have hu1 : u 1 = 0 := by
          have hd : Q.det = -u 1 := by
            simp [Q, v, Matrix.det_fin_two]
          rw [hd] at hdet0
          exact neg_eq_zero.mp hdet0
        refine ⟨u 0, ?_⟩
        ext i
        fin_cases i <;> simp [v, hu1]
      · have hu0 : u 0 = 0 := by
          have hd : Q.det = u 0 := by
            simp [Q, v, Matrix.det_fin_two]
          rw [hd] at hdet0
          exact hdet0
        refine ⟨u 1, ?_⟩
        ext i
        fin_cases i <;> simp [v, hu0]
    obtain ⟨c, hc⟩ := hcol
    have hcu : c • u = 0 := by
      calc c • u = c • (N.1 *ᵥ v) := rfl
        _ = N.1 *ᵥ (c • v) := (Matrix.mulVec_smul N.1 c v).symm
        _ = N.1 *ᵥ u := by rw [← hc]
        _ = 0 := hNu
    have hc0 : c = 0 := (smul_eq_zero.mp hcu).resolve_right hu_ne
    exact hu_ne (by simpa [hc0] using hc)
  let QG : Matrix.GeneralLinearGroup (Fin 2) k :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ_det
  have hNQ : N.1 * Q = Q * nilpotentStd k := by
    ext i j
    fin_cases j
    · change (N.1 * Q) i 0 = (Q * nilpotentStd k) i 0
      have h0 : (N.1 * Q) i 0 = (N.1 *ᵥ u) i := by
        simp [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, hNu]
      simp [Matrix.mul_apply]
    · change (N.1 * Q) i 1 = (Q * nilpotentStd k) i 1
      have h1 : (N.1 * Q) i 1 = (N.1 *ᵥ v) i := by
        simp [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h1]
      change u i = (Q * nilpotentStd k) i 1
      simp [Q, Matrix.mul_apply]
  let P : Matrix.GeneralLinearGroup (Fin 2) k := QG⁻¹
  have hP_inv : (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 = Q := by
    simp [P, QG]
  have hPQ : P.1 * Q = 1 := by
    change (QG⁻¹ * QG : Matrix.GeneralLinearGroup (Fin 2) k).1 = 1
    simp
  have hP_conj_N :
      P.1 * N.1 * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 = nilpotentStd k := by
    rw [hP_inv, Matrix.mul_assoc, hNQ, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  refine ⟨P, lam, ?_⟩
  have hh_eq : h = lam • (1 : Matrix (Fin 2) (Fin 2) k) + N.1 := by
    rw [add_comm]
    exact eq_traceFreePart_add_scalar h
  have hP_one : P.1 * (1 : Matrix (Fin 2) (Fin 2) k) *
      (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 = 1 := by
    rw [Matrix.mul_one]
    change (P * P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 = 1
    simp
  rw [hh_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hP_one, hP_conj_N]

/-- Every cyclic non-regular-semisimple element of $\mathfrak{sl}_2(k)$ is
$\mathrm{GL}_2(k)$-conjugate to the standard nilpotent matrix $N_1$. -/
theorem exists_conj_nilpotent_std_of_sl_not_reg {k : Type*} [Field k] [NeZero (2 : k)]
    {g : sl (Fin 2) k}
    (hcyc : IsCyclicMatrixField g.1) (hnreg : ¬ IsRegularSemisimpleField g.1) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) k,
      P.1 * g.1 * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 = (nilpotentStdSl k).1 := by
  obtain ⟨P, lam, hP⟩ := exists_conj_jordan_of_not_regular_semisimple hcyc hnreg
  have htr : Matrix.trace (P.1 * g.1 * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1) = 0 := by
    rw [trace_conj]
    exact g.2
  rw [hP, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
  have htr_nil : Matrix.trace (nilpotentStd k) = 0 := (nilpotentStdSl k).2
  rw [htr_nil, add_zero] at htr
  have hlam : lam = 0 := by
    have hmul : (2 : k) * lam = 0 := by simpa [nsmul_eq_mul, mul_comm] using htr
    exact (mul_eq_zero.mp hmul).resolve_left (NeZero.ne 2)
  refine ⟨P, ?_⟩
  simpa [hlam] using hP

/-- Every cyclic non-regular-semisimple element $g \in \mathfrak{sl}_2(k)$ admits a preimage
$(\alpha_1, \alpha_2) \in \mathfrak{sl}_2(k) \times \mathfrak{sl}_2(k)$ under $\bar e_m$ with
$\alpha_1^2 = 0$ and $\alpha_2$ regular semisimple. -/
theorem exists_fiber_nilpotent_regular_semisimple_of_cyclic_not_reg
    {k : Type*} [Field k] [NeZero (2 : k)]
    {g : sl (Fin 2) k}
    (hcyc : IsCyclicMatrixField g.1) (hnreg : ¬ IsRegularSemisimpleField g.1) (m : ℕ) :
    ∃ α₁ α₂ : sl (Fin 2) k,
      engelMap m α₁.1 α₂.1 = g.1 ∧ α₁.1 * α₁.1 = 0 ∧ IsRegularSemisimpleField α₂.1 := by
  obtain ⟨P, hP⟩ := exists_conj_nilpotent_std_of_sl_not_reg hcyc hnreg
  obtain ⟨β₁, β₂, heng, hsq, hreg⟩ := remark_nilpotent_engel_sl (k := k) m
  let Q : Matrix.GeneralLinearGroup (Fin 2) k := P⁻¹
  let α₁m : Matrix (Fin 2) (Fin 2) k :=
    Q.1 * β₁.1 * (Q⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1
  let α₂m : Matrix (Fin 2) (Fin 2) k :=
    Q.1 * β₂.1 * (Q⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1
  have htr₁ : Matrix.trace α₁m = 0 := by
    rw [trace_conj]
    exact β₁.2
  have htr₂ : Matrix.trace α₂m = 0 := by
    rw [trace_conj]
    exact β₂.2
  have hQinv : (Q⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 * Q.1 = 1 := by
    change (Q⁻¹ * Q : Matrix.GeneralLinearGroup (Fin 2) k).1 = 1
    simp
  have hPinv : (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 * P.1 = 1 := by
    change (P⁻¹ * P : Matrix.GeneralLinearGroup (Fin 2) k).1 = 1
    simp
  refine ⟨⟨α₁m, htr₁⟩, ⟨α₂m, htr₂⟩, ?_, ?_, ?_⟩
  · change engelMap m α₁m α₂m = g.1
    rw [engelMap_conj, heng, ← hP]
    have hQeq : (Q⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 = P.1 := by simp [Q]
    rw [hQeq]
    calc (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 *
            (P.1 * g.1 * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1) * P.1
        = ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 * P.1) * g.1 *
            ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 * P.1) := by
            simp only [Matrix.mul_assoc]
      _ = g.1 := by rw [hPinv, Matrix.one_mul, Matrix.mul_one]
  · change α₁m * α₁m = 0
    calc α₁m * α₁m
        = Q.1 * β₁.1 * ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 * Q.1) * β₁.1 *
            (Q⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 := by
            simp only [α₁m, Matrix.mul_assoc]
      _ = Q.1 * (β₁.1 * β₁.1) * (Q⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 := by
            rw [hQinv, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hsq, Matrix.mul_zero, Matrix.zero_mul]
  · change IsRegularSemisimpleField α₂m
    exact (isRegularSemisimpleField_conj Q β₂.1).mpr hreg

end JordanConjugacy

/-! ### Regular semisimplicity of the second entry -/

section RegularSemisimpleCriterion

private theorem engelMap_nilpotentStd_self_succ {R : Type*} [CommRing R] (r : ℕ) :
    engelMap (r + 1) (nilpotentStd R) (nilpotentStd R) = 0 := by
  induction r with
  | zero =>
    rw [engelMap_one, sub_self]
  | succ r ih =>
    rw [engelMap_succ, ih, Matrix.zero_mul, Matrix.mul_zero, sub_self]

private theorem engelMap_diagStd_nilpotentStd_one {R : Type*} [CommRing R] :
    engelMap 1 (diagStd R) (nilpotentStd R) = (2 : R) • nilpotentStd R := by
  rw [engelMap_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagStd, Matrix.mul_apply, Matrix.single_apply]; ring

private theorem engelMap_diagStd_nilpotentStd_add_two {R : Type*} [CommRing R] (r : ℕ) :
    engelMap (r + 2) (diagStd R) (nilpotentStd R) = 0 := by
  induction r with
  | zero =>
    rw [show (0 : ℕ) + 2 = 1 + 1 by rfl, engelMap_succ, ← engelMap_one,
      engelMap_diagStd_nilpotentStd_one, engelMap_smul_left,
      engelMap_nilpotentStd_self_succ 0, smul_zero]
  | succ r ih =>
    rw [show r + 1 + 2 = (r + 2) + 1 by omega, engelMap_succ, ih, Matrix.zero_mul,
      Matrix.mul_zero, sub_self]

private theorem engelMap_lowerNilpotentStd_nilpotentStd_one {R : Type*} [CommRing R] :
    engelMap 1 (lowerNilpotentStd R) (nilpotentStd R) = -diagStd R := by
  rw [engelMap_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerNilpotentStd, diagStd, Matrix.mul_apply, Matrix.single_apply]

private theorem engelMap_lowerNilpotentStd_nilpotentStd_two {R : Type*} [CommRing R] :
    engelMap 2 (lowerNilpotentStd R) (nilpotentStd R) = (-2 : R) • nilpotentStd R := by
  change engelMap (1 + 1) (lowerNilpotentStd R) (nilpotentStd R) = (-2 : R) • nilpotentStd R
  rw [engelMap_succ, ← engelMap_one,
    engelMap_lowerNilpotentStd_nilpotentStd_one,
    show -diagStd R = (-1 : R) • diagStd R by simp,
    engelMap_smul_left, engelMap_diagStd_nilpotentStd_one, smul_smul]
  ring_nf

private theorem engelMap_lowerNilpotentStd_nilpotentStd_add_three {R : Type*} [CommRing R]
    (r : ℕ) :
    engelMap (r + 3) (lowerNilpotentStd R) (nilpotentStd R) = 0 := by
  induction r with
  | zero =>
    rw [show (0 : ℕ) + 3 = 2 + 1 by rfl, engelMap_succ, ← engelMap_one,
      engelMap_lowerNilpotentStd_nilpotentStd_two, engelMap_smul_left,
      engelMap_nilpotentStd_self_succ 0, smul_zero]
  | succ r ih =>
    rw [show r + 1 + 3 = (r + 3) + 1 by omega, engelMap_succ, ih, Matrix.zero_mul,
      Matrix.mul_zero, sub_self]

/-- If $g \in \mathfrak{sl}_2(k)$ is regular semisimple and $g = \bar e_{m+1}(h_1, h_2)$ for
some $h_1, h_2 \in \mathrm{M}_2(k)$ with $m \ge 1$, then $h_2$ must be regular semisimple. -/
theorem prop_h2_regular_semisimple {k : Type*} [Field k] [NeZero (2 : k)]
    {g : sl (Fin 2) k} (hg : IsRegularSemisimpleField g.1)
    {h₁ h₂ : Matrix (Fin 2) (Fin 2) k} {m : ℕ} (hm : 1 ≤ m)
    (heq : g.1 = engelMap (m + 1) h₁ h₂) :
    IsRegularSemisimpleField h₂ := by
  by_contra hnreg
  have hg_det : g.1.det ≠ 0 := (isRegularSemisimpleField_sl_iff_det_ne_zero g).mp hg
  have hh₂_cyc : IsCyclicMatrixField h₂ := by
    rw [isCyclicMatrixField_fin_two_iff_not_scalar]
    intro c hc
    have h0 : g.1 = 0 := by
      rw [heq, hc]
      exact engelMap_scalar_right m c h₁
    exact hg_det (by simp [h0])
  obtain ⟨J, lam, hJ⟩ := exists_conj_jordan_of_not_regular_semisimple hh₂_cyc hnreg
  let β₁ : Matrix (Fin 2) (Fin 2) k :=
    J.1 * h₁ * (J⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1
  let β₂ : Matrix (Fin 2) (Fin 2) k :=
    J.1 * h₂ * (J⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1
  let ghat : Matrix (Fin 2) (Fin 2) k :=
    J.1 * g.1 * (J⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1
  have hghat_eq : ghat = engelMap (m + 1) β₁ β₂ := by
    rw [engelMap_conj, ← heq]
  have hghat_nil : ghat = engelMap (m + 1) β₁ (nilpotentStd k) := by
    rw [hghat_eq, show β₂ = nilpotentStd k + lam • (1 : Matrix (Fin 2) (Fin 2) k) by
      rw [add_comm]; exact hJ, engelMap_add_scalar_right]
  let βhat₁ : sl (Fin 2) k := traceFreePart β₁
  have hghat_sl : ghat = engelMap (m + 1) βhat₁.1 (nilpotentStd k) := by
    rw [hghat_nil]
    conv_lhs => rw [eq_traceFreePart_add_scalar β₁]
    exact engelMap_add_scalar_left m _ βhat₁.1 (nilpotentStd k)
  set γ₂ : k := βhat₁.1 0 1
  set γ₃ : k := βhat₁.1 1 0
  set γ₁ : k := βhat₁.1 0 0
  have hbasis : βhat₁.1 =
      γ₂ • nilpotentStd k + γ₃ • lowerNilpotentStd k + γ₁ • diagStd k := by
    have h := TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle βhat₁ zero_ne_one
    have hval := congr_arg Subtype.val h
    simpa [nilpotentStd_def, lowerNilpotentStd, diagStd, γ₁, γ₂, γ₃] using hval
  have hexp : ghat =
      γ₂ • engelMap (m + 1) (nilpotentStd k) (nilpotentStd k) +
      γ₃ • engelMap (m + 1) (lowerNilpotentStd k) (nilpotentStd k) +
      γ₁ • engelMap (m + 1) (diagStd k) (nilpotentStd k) := by
    rw [hghat_sl, hbasis, engelMap_add_left, engelMap_add_left, engelMap_smul_left,
      engelMap_smul_left, engelMap_smul_left]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hghat_sq : ghat * ghat = 0 := by
    rw [hexp, engelMap_nilpotentStd_self_succ (r + 1), smul_zero, zero_add,
      engelMap_diagStd_nilpotentStd_add_two r, smul_zero, add_zero]
    cases r with
    | zero =>
      rw [engelMap_lowerNilpotentStd_nilpotentStd_two, smul_smul, Matrix.smul_mul,
        Matrix.mul_smul, nilpotentStd_mul_self, smul_zero, smul_zero]
    | succ s =>
      rw [show s + 1 + 1 + 1 = s + 3 by omega,
        engelMap_lowerNilpotentStd_nilpotentStd_add_three s, smul_zero, Matrix.zero_mul]
  have hdet_sq : ghat.det * ghat.det = 0 := by
    rw [← Matrix.det_mul, hghat_sq, Matrix.det_zero]
  have hghat_det : ghat.det = 0 := mul_self_eq_zero.mp hdet_sq
  rw [det_conj] at hghat_det
  exact hg_det hghat_det

/-- If $A = \bar e_{m+1}(g_1, g_2)$ for some $g_1, g_2 \in \mathrm{M}_2(k)$, then replacing $g_1$
by its trace-free part $\widehat{g}_1 = g_1 - 2^{-1}\mathrm{tr}(g_1) I \in \mathfrak{sl}_2(k)$
preserves the value of $\bar e_{m+1}$. -/
theorem remark_regular_semi_criterion_sl {k : Type*} [Field k] [NeZero (2 : k)]
    (m : ℕ) {A g₁ g₂ : Matrix (Fin 2) (Fin 2) k} (hA : A = engelMap (m + 1) g₁ g₂) :
    ∃ ghat₁ : sl (Fin 2) k, A = engelMap (m + 1) ghat₁.1 g₂ := by
  refine ⟨traceFreePart g₁, ?_⟩
  rw [hA]
  conv_lhs => rw [eq_traceFreePart_add_scalar g₁]
  exact engelMap_add_scalar_left m _ (traceFreePart g₁).1 g₂

end RegularSemisimpleCriterion

end Papers.arxiv_2607_21171
