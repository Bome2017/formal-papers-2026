module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eimear Byrne, Alain Couvreur, Lucien
   François, "Decoding Algorithms for Tensor Codes", arXiv:2604.16105 (v1),
   https://arxiv.org/abs/2604.16105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16105.LeftFactorization
public import Papers.arxiv_2604_16105.Distances
public import PaperLib.FieldTheory.Finite.LinearizedPolynomial

import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2604_16105.PolynomialRadicals

/-!
# Radical Decoding of Evaluation Roth-Tensor Codes

This module formalizes Subsections 4.3 and 4.4 (`\label{subsec:decodinglinearisedproblem}`,
lines 1205–1286) and the support cardinality identity at line 1457 of Eimear
Byrne, Alain Couvreur, and Lucien François, *"Decoding Algorithms for Tensor Codes"*
(`arXiv:2604.16105v1`):

1. **Support Helpers and Problem 4.7 (`\label{pb:Linearisedproblem}`, Equation (10))**:
   - Coordinate embeddings `embedNat` and `diagSetAddFin` bridging `Fin n × Fin n` supports and
     `ℕ × ℕ` diagonal sums $\mathcal{S} + \llbracket 0, t \rrbracket$.
   - Solution predicate `IsRadicalProbSol` for Equation (10) and its quotient characterization
     (Remark 4.8, `isRadicalProbSol_iff_quot`).

2. **Radical Decoding Criterion and Sum Slice-Space Bound (Theorem 4.9 & Corollary 4.10)**:
   - Uniqueness / factorisability criterion `radicalCriterion` (Theorem 4.9) showing $V \circ f
     = N$ whenever
     $\min(w_{\mathrm{ss}_1}(E), w_{\mathrm{ss}_2}(E)) \le \Theta \le n - \mu - 1$ and
     $t = n - \mu - 1 - \Theta$.
   - Combined weight `sumSliceWeight` ($w_{\Sigma\mathrm{ss}}(E) = w_{\mathrm{fs}_3}(E) +
     \min(w_{\mathrm{ss}_1}(E), w_{\mathrm{ss}_2}(E))$) and Corollary 4.10
     (`decodingConditionRadical`, Equation (11)).

3. **Interpolation Existence, Algorithms 3 & 4, and Corollary 4.11**:
   - Linearised polynomial bridge `polyToLinearizedPoly` and existence of a non-zero
     annihilating $q$-polynomial of $q$-degree $w_{\mathrm{fs}_3}(E)$ via
     `Submodule.subspacePolynomial` (`exists_nonzero_annihilating_linearizedPoly`,
     `exists_nonzero_sol_of_fibreWeight3_le`).
   - Algorithm 3 (`algRadicalDecWithWeight`) and its soundness (`algRadicalDecWithWeight_eq_some`).
   - Non-zero solution equivalence `sol_ne_zero_iff_fst_ne_zero`, sharp minimal-$q$-degree
     characterization (Corollary 4.11,
     `exists_nonzero_radicalProbSol_iff`, `compBivar_eq_of_minimal_deg`), and Algorithm 4
     (`algRadicalDec`, `algRadicalDec_eq_some`).

4. **Extended-Radius Disjointness Criterion and Dimension Bound (Subsection 4.4, Eqs (13)–(15))**:
   - Matrix entrywise evaluation `evalLinearizedMatrix` and error-evaluation subspace
     `errorPolyEvalSubmodule` ($\mathcal{V}_{t, E}$, Equation (13)).
   - Lemma 4.13 (`evalLinearizedMatrix_eq_zero_of_disjoint`, Equation (14)).
   - Support cardinality formula `card_sq_diagSetAdd` ($|\llbracket 0, \mu \rrbracket^2 +
     \llbracket 0, t \rrbracket| = (\mu + 1)^2 + (2\mu + 1)t$, line 1457) and the corrected
     dimension bound (Equation (15), `finrank_evalRothCode_add_finrank_errorPolyEval_le`).

## Main declarations

- `Papers.arxiv_2604_16105.embedNat`, `Papers.arxiv_2604_16105.diagSetAddFin`,
  `Papers.arxiv_2604_16105.IsRadicalProbSol`,
  `Papers.arxiv_2604_16105.isRadicalProbSol_iff_quot`
- `Papers.arxiv_2604_16105.radicalCriterion`,
  `Papers.arxiv_2604_16105.sumSliceWeight`,
  `Papers.arxiv_2604_16105.decodingConditionRadical`
- `Papers.arxiv_2604_16105.polyToLinearizedPoly`,
  `Papers.arxiv_2604_16105.exists_nonzero_annihilating_linearizedPoly`,
  `Papers.arxiv_2604_16105.exists_nonzero_sol_of_fibreWeight3_le`
- `Papers.arxiv_2604_16105.algRadicalDecWithWeight`,
  `Papers.arxiv_2604_16105.algRadicalDecWithWeight_eq_some`,
  `Papers.arxiv_2604_16105.sol_ne_zero_iff_fst_ne_zero`,
  `Papers.arxiv_2604_16105.exists_nonzero_radicalProbSol_iff`,
  `Papers.arxiv_2604_16105.algRadicalDec`, `Papers.arxiv_2604_16105.algRadicalDec_eq_some`
- `Papers.arxiv_2604_16105.evalLinearizedMatrix`,
  `Papers.arxiv_2604_16105.errorPolyEvalSubmodule`,
  `Papers.arxiv_2604_16105.evalLinearizedMatrix_eq_zero_of_disjoint`,
  `Papers.arxiv_2604_16105.card_sq_diagSetAdd`,
  `Papers.arxiv_2604_16105.finrank_evalRothCode_add_finrank_errorPolyEval_le`

## Source correspondence

- Subsection 4.3 (`\label{pb:Linearisedproblem}`, Equation (10), Equation (11)): `IsRadicalProbSol`,
  `isRadicalProbSol_iff_quot`, `radicalCriterion`, `sumSliceWeight`, `decodingConditionRadical`,
  `algRadicalDecWithWeight`, `exists_nonzero_radicalProbSol_iff`, `algRadicalDec`.
- Subsection 4.4 (lines 1205–1286, Equations (13)–(15)) and line 1457:
  `evalLinearizedMatrix`, `errorPolyEvalSubmodule`, `evalLinearizedMatrix_eq_zero_of_disjoint`,
  `card_sq_diagSetAdd`, `finrank_evalRothCode_add_finrank_errorPolyEval_le`.

## Formalization Notes

- In the proof of Corollary 4.11 (line 1174), the paper twice writes
  $\max_{j \in \{1,2\}} w_{\mathrm{ss}_j}(E)$ instead of
  $\min_{j \in \{1,2\}} w_{\mathrm{ss}_j}(E)$.
- In Algorithm 4 (line 1195), the search is written $\delta \ge 1$; searching over $\delta \ge 0$
  (`algRadicalDec`) also handles the zero-error case $E = 0$ when $\mu = n - 2$ (where
  $n - \mu - 2 = 0$), while coinciding with $\delta = w_{\mathrm{fs}_3}(E) \ge 1$ whenever
  $E \ne 0$.
- In Subsection 4.4 (lines 1267 and 1279–1284), the paper writes
  $(\mu + 1)^2 + t(2\mu - 1)$ instead of $(\mu + 1)^2 + (2\mu + 1)t$ for
  $|\llbracket 0, \mu \rrbracket^2 + \llbracket 0, t \rrbracket|$ (cf. line 1457); the total
  dimension bound $\le n^2$ in Equation (15) still holds for all $0 \le \mu \le n - 2$ and
  $t \le n - \mu - 1$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_16105

/-! ### Support Helpers and Problem 4.7 -/

section SupportHelpers

/-- Embedding of a finset of `Fin n × Fin n` into `ℕ × ℕ` via coordinate projections. -/
def embedNat {n : ℕ} (S : Finset (Fin n × Fin n)) : Finset (ℕ × ℕ) :=
  S.image fun p ↦ (p.1.1, p.2.1)

/-- Defining equation for `embedNat`. -/
theorem embedNat_def {n : ℕ} (S : Finset (Fin n × Fin n)) :
    embedNat S = S.image (fun p ↦ (p.1.1, p.2.1)) := by rfl

@[simp, grind =] lemma mem_embedNat {n : ℕ} (S : Finset (Fin n × Fin n)) (x : ℕ × ℕ) :
    x ∈ embedNat S ↔ ∃ p ∈ S, (p.1.1, p.2.1) = x := by
  rw [embedNat_def, Finset.mem_image]

lemma embedNat_mono {n : ℕ} {S₁ S₂ : Finset (Fin n × Fin n)} (h : S₁ ⊆ S₂) :
    embedNat S₁ ⊆ embedNat S₂ := by
  intro x hx
  rcases (mem_embedNat S₁ x).mp hx with ⟨p, hp, rfl⟩
  exact (mem_embedNat S₂ _).mpr ⟨p, h hp, rfl⟩

lemma lt_of_mem_embedNat {n : ℕ} {S : Finset (Fin n × Fin n)} {x : ℕ × ℕ}
    (hx : x ∈ embedNat S) : x.1 < n ∧ x.2 < n := by
  rcases (mem_embedNat S x).mp hx with ⟨p, _, rfl⟩
  exact ⟨p.1.isLt, p.2.isLt⟩

lemma embedNat_finIic_prod {n : ℕ} {μ : ℕ} (hμ : μ < n) :
    embedNat (finIic (n := n) μ ×ˢ finIic (n := n) μ) = Finset.Iic μ ×ˢ Finset.Iic μ := by
  ext ⟨a, b⟩
  simp only [mem_embedNat, Finset.mem_product, mem_finIic, Finset.mem_Iic]
  constructor
  · rintro ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, hEq⟩
    rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
    exact ⟨hp₁, hp₂⟩
  · rintro ⟨ha, hb⟩
    refine ⟨(⟨a, lt_of_le_of_lt ha hμ⟩, ⟨b, lt_of_le_of_lt hb hμ⟩), ⟨ha, hb⟩, rfl⟩

/-- The `Fin n × Fin n` restriction of the diagonal sum $\mathcal{S} + \llbracket 0, t \rrbracket$
(matching $\mathcal{S} + \llbracket 0, t \rrbracket$ when all entries have coordinates $< n$). -/
def diagSetAddFin (n : ℕ) (S : Finset (Fin n × Fin n)) (t : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦
    (p.1.1, p.2.1) ∈ diagSetAdd (embedNat S) (Finset.Iic t)

/-- Defining equation for `diagSetAddFin`. -/
theorem diagSetAddFin_def (n : ℕ) (S : Finset (Fin n × Fin n)) (t : ℕ) :
    diagSetAddFin n S t = Finset.univ.filter
      (fun p : Fin n × Fin n ↦ (p.1.1, p.2.1) ∈ diagSetAdd (embedNat S) (Finset.Iic t)) := by
  rfl

@[simp, grind =] lemma mem_diagSetAddFin {n : ℕ} (S : Finset (Fin n × Fin n)) (t : ℕ)
    (p : Fin n × Fin n) :
    p ∈ diagSetAddFin n S t ↔ (p.1.1, p.2.1) ∈ diagSetAdd (embedNat S) (Finset.Iic t) := by
  simp [diagSetAddFin_def]

lemma subset_diagSetAddFin {n : ℕ} (S : Finset (Fin n × Fin n)) (t : ℕ) :
    S ⊆ diagSetAddFin n S t := by
  intro p hp
  rw [mem_diagSetAddFin, mem_diagSetAdd]
  refine ⟨(p.1.1, p.2.1), (mem_embedNat S _).mpr ⟨p, hp, rfl⟩,
    0, Finset.mem_Iic.mpr (Nat.zero_le t), Prod.ext rfl rfl⟩

lemma embedNat_diagSetAddFin_eq {n : ℕ} {S : Finset (Fin n × Fin n)} {t : ℕ}
    (hbound : ∀ s ∈ S, s.1.1 + t < n ∧ s.2.1 + t < n) :
    embedNat (diagSetAddFin n S t) = diagSetAdd (embedNat S) (Finset.Iic t) := by
  ext ⟨a, b⟩
  simp only [mem_embedNat, mem_diagSetAddFin]
  constructor
  · rintro ⟨p, hp, hEq⟩
    rwa [← hEq]
  · intro hab
    rcases mem_diagSetAdd.mp hab with ⟨i, hi, r, hr, hshift⟩
    rcases (mem_embedNat S i).mp hi with ⟨s, hs, rfl⟩
    have hr_le : r ≤ t := Finset.mem_Iic.mp hr
    have hlt := hbound s hs
    have ha : a < n := by
      have ha' := (Prod.ext_iff.mp hshift).1
      rw [diagShift_apply] at ha'
      omega
    have hb : b < n := by
      have hb' := (Prod.ext_iff.mp hshift).2
      rw [diagShift_apply] at hb'
      omega
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
    exact hab

lemma card_diagSetAddFin_eq {n : ℕ} {S : Finset (Fin n × Fin n)} {t : ℕ}
    (hbound : ∀ s ∈ S, s.1.1 + t < n ∧ s.2.1 + t < n) :
    (diagSetAddFin n S t).card = (diagSetAdd (embedNat S) (Finset.Iic t)).card := by
  rw [← embedNat_diagSetAddFin_eq hbound, embedNat_def]
  exact (Finset.card_image_of_injective _ fun a b h ↦ by
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)).symm

end SupportHelpers

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (α →₀ M)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom (M := M) a) f s

section EvaluationBridge

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

private lemma evalBilinear_mem_evalRothCode {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {S : Finset (Fin n × Fin n)} {P : BilinearizedPoly L}
    (hP : P.support ⊆ embedNat S) :
    Matrix.of (fun i₁ i₂ ↦ evalBilinear F P (α i₁) (α i₂)) ∈ evalRothCode α S := by
  let q : BilinearizedPoly L ⧸ subspaceUXY L n := Submodule.Quotient.mk P
  have hq_mem : q ∈ polyRothCode L S := by
    have hPsum : P = ∑ s ∈ P.support, Finsupp.single s (P s) := (Finsupp.sum_single P).symm
    have hq_sum : q = ∑ s ∈ P.support,
        P s • Submodule.Quotient.mk (Finsupp.single s (1 : L)) := by
      change (subspaceUXY L n).mkQ P = _
      conv_lhs => rw [hPsum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change Submodule.Quotient.mk (Finsupp.single s (P s)) = _
      rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hq_sum]
    refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
    rcases (mem_embedNat S s).mp (hP hs) with ⟨p, hp, hp_eq⟩
    have hqp : Submodule.Quotient.mk (Finsupp.single s (1 : L)) = quotBasis L n p := by
      rw [quotBasis_apply, ← hp_eq]
    rw [hqp, polyRothCode_def]
    exact Submodule.subset_span ⟨p, hp, rfl⟩
  rw [evalRothCode_def, Submodule.mem_map]
  refine ⟨q, hq_mem, ?_⟩
  ext i₁ i₂
  exact quotEvalEquiv_mk_apply α P i₁ i₂

private lemma eq_zero_of_evalBilinear_eq_zero {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {D : BilinearizedPoly L}
    (hD_lt : ∀ s ∈ D.support, s.1 < n ∧ s.2 < n)
    (heval : ∀ i₁ i₂ : Fin n, evalBilinear F D (α i₁) (α i₂) = 0) : D = 0 := by
  have hq : quotEvalEquiv α (Submodule.Quotient.mk D) = 0 := by
    ext i₁ i₂
    rw [quotEvalEquiv_mk_apply, heval i₁ i₂]
    rfl
  have hmk : (Submodule.Quotient.mk D : BilinearizedPoly L ⧸ subspaceUXY L n) = 0 :=
    (quotEvalEquiv α).injective (hq.trans (map_zero _).symm)
  let toFin : (ℕ × ℕ) → Fin n × Fin n := fun s ↦
    if hs : s.1 < n ∧ s.2 < n then (⟨s.1, hs.1⟩, ⟨s.2, hs.2⟩) else (0, 0)
  have hDsum : D = ∑ s ∈ D.support, Finsupp.single s (D s) := (Finsupp.sum_single D).symm
  have hmk_sum : (∑ s ∈ D.support, D s • quotBasis L n (toFin s)) = 0 := by
    rw [← hmk]
    change _ = (subspaceUXY L n).mkQ D
    conv_rhs => rw [hDsum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hslt := hD_lt s hs
    have hto : toFin s = (⟨s.1, hslt.1⟩, ⟨s.2, hslt.2⟩) := by
      dsimp only [toFin]; split_ifs; rfl
    change _ = Submodule.Quotient.mk (Finsupp.single s (D s))
    rw [hto, quotBasis_apply, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  ext s
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hs : s ∈ D.support
  · have hrepr := congrArg (fun q ↦ (quotBasis L n).repr q (toFin s)) hmk_sum
    rw [map_sum, finsupp_sum_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hrepr
    rw [Finset.sum_eq_single s] at hrepr
    · simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same] at hrepr
      exact hrepr
    · intro s' hs' hne
      have hneq : toFin s' ≠ toFin s := by
        intro heq
        have hs1 := hD_lt s hs
        have hs2 := hD_lt s' hs'
        have hto1 : toFin s = (⟨s.1, hs1.1⟩, ⟨s.2, hs1.2⟩) := by
          dsimp only [toFin]; split_ifs; rfl
        have hto2 : toFin s' = (⟨s'.1, hs2.1⟩, ⟨s'.2, hs2.2⟩) := by
          dsimp only [toFin]; split_ifs; rfl
        rw [hto1, hto2] at heq
        rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
        exact hne (Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2))
      simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_apply, hneq, ↓reduceIte]
    · intro hnot; exact (hnot hs).elim
  · exact Finsupp.notMem_support_iff.mp hs

end EvaluationBridge

section Problem4_9

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

variable (F) in
/-- **Problem 4.7 (`\label{pb:Linearisedproblem}`, Equation (10))**: A pair
$(V(Z), N(X, Y)) \in \mathscr{M}_{q, L}[Z] \times \mathscr{M}_{q, L}[X, Y]$ is a solution for
$(\mathcal{S}, t, R)$ if $q\text{-}\deg V \le t$, $\mathrm{Supp}(N) \subseteq
\mathcal{S} + \llbracket 0, t \rrbracket$, and $V(R_{i_1, i_2}) = N(\alpha_{i_1}, \alpha_{i_2})$
for all $i_1, i_2 \in \mathrm{Fin}\ n$. -/
def IsRadicalProbSol {n : ℕ}
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) (t : ℕ)
    (R : Matrix (Fin n) (Fin n) L) (V : LinearizedPoly L) (N : BilinearizedPoly L) : Prop :=
  V.support ⊆ Finset.Iic t ∧
    N.support ⊆ diagSetAdd (embedNat S) (Finset.Iic t) ∧
    ∀ i₁ i₂ : Fin n, evalUniLinearMap F V (R i₁ i₂) = evalBilinear F N (α i₁) (α i₂)

/-- Defining equation for `IsRadicalProbSol`. -/
theorem isRadicalProbSol_def {n : ℕ}
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) (t : ℕ)
    (R : Matrix (Fin n) (Fin n) L) (V : LinearizedPoly L) (N : BilinearizedPoly L) :
    IsRadicalProbSol F α S t R V N =
      (V.support ⊆ Finset.Iic t ∧
        N.support ⊆ diagSetAdd (embedNat S) (Finset.Iic t) ∧
        ∀ i₁ i₂ : Fin n, evalUniLinearMap F V (R i₁ i₂) = evalBilinear F N (α i₁) (α i₂)) := by
  rfl

/-- **Remark 4.8**: If $P(X, Y)$ represents the coset $\mathrm{ev}^{-1}(R)$ in
$\mathscr{M}_{q, L}[X, Y] / U_{X, Y}$, then Equation (10) is equivalent to
$V(P(X, Y)) - N(X, Y) \in U_{X, Y}$, i.e. $\overline{V \circ P} = \overline{N}$. -/
theorem isRadicalProbSol_iff_quot {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) (t : ℕ)
    {R : Matrix (Fin n) (Fin n) L} {P : BilinearizedPoly L}
    (hP : quotEvalEquiv α (Submodule.Quotient.mk P) = R)
    (V : LinearizedPoly L) (N : BilinearizedPoly L) :
    IsRadicalProbSol F α S t R V N ↔
      V.support ⊆ Finset.Iic t ∧
        N.support ⊆ diagSetAdd (embedNat S) (Finset.Iic t) ∧
        compBivar F V P - N ∈ subspaceUXY L n := by
  have hP_eval : ∀ i₁ i₂ : Fin n, evalBilinear F P (α i₁) (α i₂) = R i₁ i₂ := by
    intro i₁ i₂
    rw [← quotEvalEquiv_mk_apply α P i₁ i₂, hP]
  have heq : (∀ i₁ i₂ : Fin n, evalUniLinearMap F V (R i₁ i₂) = evalBilinear F N (α i₁) (α i₂)) ↔
      compBivar F V P - N ∈ subspaceUXY L n := by
    have hsub : (compBivar F V P - N ∈ subspaceUXY L n) ↔
        (Submodule.Quotient.mk (compBivar F V P) : BilinearizedPoly L ⧸ subspaceUXY L n) =
          Submodule.Quotient.mk N := by
      rw [← Submodule.Quotient.eq, eq_comm]
    rw [hsub]
    constructor
    · intro h
      apply (quotEvalEquiv α).injective
      ext i₁ i₂
      rw [quotEvalEquiv_mk_apply, quotEvalEquiv_mk_apply, evalBilinear_compBivar, hP_eval i₁ i₂,
        h i₁ i₂]
    · intro h i₁ i₂
      have hmat := congr_arg (fun q ↦ quotEvalEquiv α q i₁ i₂) h
      rw [quotEvalEquiv_mk_apply, quotEvalEquiv_mk_apply, evalBilinear_compBivar] at hmat
      rw [hP_eval i₁ i₂] at hmat
      exact hmat
  rw [isRadicalProbSol_def, heq]

end Problem4_9

/-! ### Theorem 4.9 and Corollary 4.10 -/

section RadicalCriterion

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

private lemma evalBilinear_sub (P Q : BilinearizedPoly L) :
    evalBilinear F (P - Q) = evalBilinear F P - evalBilinear F Q := by
  refine eq_sub_of_add_eq ?_
  rw [← evalBilinear_add, sub_add_cancel]

/-- **Theorem 4.9**: Let $\mu \in \llbracket 0, n-2 \rrbracket$,
$\mathcal{S} = \llbracket 0, \mu \rrbracket^2$, $f \in \mathcal{C}(\mathcal{S})$ with
$C = \mathrm{ev}_\alpha(f)$, and $R = C + E$. If $\Theta \le n - \mu - 1$ satisfies
$\min(w_{\mathrm{ss}_1}(E), w_{\mathrm{ss}_2}(E)) \le \Theta$, then every solution $(V, N)$ of
Problem 4.7 with $t = n - \mu - 1 - \Theta$ satisfies $V(f(X, Y)) = N(X, Y)$. -/
theorem radicalCriterion {n μ Θ : ℕ} (hμ : μ + 1 < n) (hΘ : Θ ≤ n - μ - 1)
    (α : Module.Basis (Fin n) F L) {f : BilinearizedPoly L}
    (hf : f.support ⊆ embedNat (finIic (n := n) μ ×ˢ finIic (n := n) μ))
    {E : Matrix (Fin n) (Fin n) L}
    (hmin : min (sliceWeight1 F E) (sliceWeight2 F E) ≤ Θ)
    {V : LinearizedPoly L} {N : BilinearizedPoly L}
    (hsol : IsRadicalProbSol F α (finIic (n := n) μ ×ˢ finIic (n := n) μ)
      (n - μ - 1 - Θ) (Matrix.of (fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂)) + E) V N) :
    compBivar F V f = N := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have hfinL : Module.finrank F L = n := by
    rw [Module.finrank_eq_card_basis α, Fintype.card_fin]
  set t : ℕ := n - μ - 1 - Θ
  set S : Finset (Fin n × Fin n) := finIic (n := n) μ ×ˢ finIic (n := n) μ
  set C : Matrix (Fin n) (Fin n) L := Matrix.of fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂)
  rcases hsol with ⟨hV, hN, heval⟩
  let D : BilinearizedPoly L := compBivar F V f - N
  by_contra hne
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
  have hD_supp : D.support ⊆ diagSetAdd (embedNat S) (Finset.Iic t) := by
    have hcomp_supp : (compBivar F V f).support ⊆ diagSetAdd (embedNat S) (Finset.Iic t) :=
      supp_compBivar_subset hV hf
    intro s hs
    rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h1 | h2
    · exact hcomp_supp h1
    · exact hN h2
  have hD_bound : ∀ s ∈ D.support, s.1 ≤ μ + t ∧ s.2 ≤ μ + t := by
    intro s hs
    rcases mem_diagSetAdd.mp (hD_supp hs) with ⟨i, hi, r, hr, hshift⟩
    rw [embedNat_finIic_prod (by omega : μ < n), Finset.mem_product, Finset.mem_Iic,
      Finset.mem_Iic] at hi
    have hr_le : r ≤ t := Finset.mem_Iic.mp hr
    have hs1 : s.1 = i.1 + r := by rw [← hshift, diagShift_apply]
    have hs2 : s.2 = i.2 + r := by rw [← hshift, diagShift_apply]
    exact ⟨by omega, by omega⟩
  have hD_lt : ∀ s ∈ D.support, s.1 < n ∧ s.2 < n := fun s hs ↦ by
    have hb := hD_bound s hs
    exact ⟨by omega, by omega⟩
  have hqDegX_le : qDegX D ≤ n - Θ - 1 := by
    rw [qDegX_def, Finset.sup_le_iff]
    intro s hs
    have hb := hD_bound s hs
    omega
  have hqDegY_le : qDegY D ≤ n - Θ - 1 := by
    rw [qDegY_def, Finset.sup_le_iff]
    intro s hs
    have hb := hD_bound s hs
    omega
  have hD_eval : ∀ i₁ i₂ : Fin n,
      evalBilinear F D (α i₁) (α i₂) = evalUniLinearMap F V (-E i₁ i₂) := by
    intro i₁ i₂
    have hcomp_ev : evalBilinear F (compBivar F V f) (α i₁) (α i₂) =
        evalUniLinearMap F V (C i₁ i₂) := by
      rw [evalBilinear_compBivar]
      rfl
    have hev := heval i₁ i₂
    rw [Matrix.add_apply] at hev
    calc evalBilinear F D (α i₁) (α i₂)
        = evalBilinear F (compBivar F V f) (α i₁) (α i₂) - evalBilinear F N (α i₁) (α i₂) := by
          dsimp only [D]
          rw [evalBilinear_sub, LinearMap.sub_apply, LinearMap.sub_apply]
      _ = evalUniLinearMap F V (C i₁ i₂) - evalUniLinearMap F V (C i₁ i₂ + E i₁ i₂) := by
          rw [hcomp_ev, hev]
      _ = evalUniLinearMap F V (-E i₁ i₂) := by
          rw [map_add, map_neg, sub_add_eq_sub_sub, sub_self, zero_sub]
  let Vpi : (Fin n → L) →ₗ[F] (Fin n → L) :=
    { toFun := fun v j ↦ evalUniLinearMap F V (v j)
      map_add' := fun u v ↦ by ext j; exact map_add (evalUniLinearMap F V) (u j) (v j)
      map_smul' := fun c v ↦ by ext j; exact map_smul (evalUniLinearMap F V) c (v j) }
  rcases min_le_iff.mp hmin with hss1 | hss2
  · let rowEvalMap : L →ₗ[F] (Fin n → L) :=
      { toFun := fun x i₂ ↦ evalBilinear F D x (α i₂)
        map_add' := fun x₁ x₂ ↦ by
          ext i₂
          exact LinearMap.congr_fun ((evalBilinear F D).map_add x₁ x₂) (α i₂)
        map_smul' := fun c x ↦ by
          ext i₂
          exact LinearMap.congr_fun ((evalBilinear F D).map_smul c x) (α i₂) }
    have hker : LinearMap.ker rowEvalMap = leftRadicalSubmodule (evalBilinear F D) := by
      ext x
      rw [LinearMap.mem_ker, mem_leftRadicalSubmodule]
      constructor
      · intro hx y
        have hy := α.sum_repr y
        rw [← hy, map_sum]
        refine Finset.sum_eq_zero fun i₂ _ ↦ ?_
        have hxi : evalBilinear F D x (α i₂) = 0 := congr_fun hx i₂
        rw [map_smul, hxi, smul_zero]
      · intro hx
        ext i₂
        exact hx (α i₂)
    have hrange : LinearMap.range rowEvalMap ≤ (rowSpanSubmodule F E).map Vpi := by
      rintro v ⟨x, rfl⟩
      rw [← α.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun i₁ _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.mem_map.mpr ⟨-E i₁, Submodule.neg_mem _ ?_, ?_⟩
      · rw [rowSpanSubmodule_def]
        exact Submodule.subset_span ⟨i₁, rfl⟩
      · ext i₂
        exact (hD_eval i₁ i₂).symm
    have hdim_range : Module.finrank F (LinearMap.range rowEvalMap) ≤ Θ := by
      have _ : Module.Finite F (rowSpanSubmodule F E) :=
        Module.Finite.span_of_finite F (Set.finite_range _)
      calc Module.finrank F (LinearMap.range rowEvalMap)
          ≤ Module.finrank F ((rowSpanSubmodule F E).map Vpi) := Submodule.finrank_mono hrange
        _ ≤ Module.finrank F (rowSpanSubmodule F E) := Submodule.finrank_map_le _ _
        _ = sliceWeight1 F E := (sliceWeight1_def F E).symm
        _ ≤ Θ := hss1
    have hrn := LinearMap.finrank_range_add_finrank_ker rowEvalMap
    rw [hfinL, hker] at hrn
    have hrad := finrank_leftRadical_le_qDegX α D hD_ne (fun s hs ↦ (hD_lt s hs).2)
    omega
  · let colEvalMap : L →ₗ[F] (Fin n → L) :=
      { toFun := fun y i₁ ↦ evalBilinear F D (α i₁) y
        map_add' := fun y₁ y₂ ↦ by
          ext i₁
          exact (evalBilinear F D (α i₁)).map_add y₁ y₂
        map_smul' := fun c y ↦ by
          ext i₁
          exact (evalBilinear F D (α i₁)).map_smul c y }
    have hker : LinearMap.ker colEvalMap = rightRadicalSubmodule (evalBilinear F D) := by
      ext y
      rw [LinearMap.mem_ker, mem_rightRadicalSubmodule]
      constructor
      · intro hy x
        have hx := α.sum_repr x
        rw [← hx, map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i₁ _ ↦ ?_
        have hyi : evalBilinear F D (α i₁) y = 0 := congr_fun hy i₁
        rw [map_smul, LinearMap.smul_apply, hyi, smul_zero]
      · intro hy
        ext i₁
        exact hy (α i₁)
    have hrange : LinearMap.range colEvalMap ≤ (colSpanSubmodule F E).map Vpi := by
      rintro v ⟨y, rfl⟩
      rw [← α.sum_repr y, map_sum]
      refine Submodule.sum_mem _ fun i₂ _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.mem_map.mpr ⟨-(fun i₁ ↦ E i₁ i₂), Submodule.neg_mem _ ?_, ?_⟩
      · rw [colSpanSubmodule_def]
        exact Submodule.subset_span ⟨i₂, rfl⟩
      · ext i₁
        exact (hD_eval i₁ i₂).symm
    have hdim_range : Module.finrank F (LinearMap.range colEvalMap) ≤ Θ := by
      have _ : Module.Finite F (colSpanSubmodule F E) :=
        Module.Finite.span_of_finite F (Set.finite_range _)
      calc Module.finrank F (LinearMap.range colEvalMap)
          ≤ Module.finrank F ((colSpanSubmodule F E).map Vpi) := Submodule.finrank_mono hrange
        _ ≤ Module.finrank F (colSpanSubmodule F E) := Submodule.finrank_map_le _ _
        _ = sliceWeight2 F E := (sliceWeight2_def F E).symm
        _ ≤ Θ := hss2
    have hrn := LinearMap.finrank_range_add_finrank_ker colEvalMap
    rw [hfinL, hker] at hrn
    have hrad := finrank_rightRadical_le_qDegY α D hD_ne (fun s hs ↦ (hD_lt s hs).1)
    omega

end RadicalCriterion

section SumSliceWeightSection

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

variable (F) in
/-- Combined slice-and-fibre weight
$w_{\Sigma\mathrm{ss}}(E) := w_{\mathrm{fs}_3}(E) +
\min(w_{\mathrm{ss}_1}(E), w_{\mathrm{ss}_2}(E))$ from Equation (11). -/
noncomputable def sumSliceWeight {n : ℕ} (E : Matrix (Fin n) (Fin n) L) : ℕ :=
  fibreWeight3 F E + min (sliceWeight1 F E) (sliceWeight2 F E)

/-- Defining equation for `sumSliceWeight`. -/
theorem sumSliceWeight_def {n : ℕ} (E : Matrix (Fin n) (Fin n) L) :
    sumSliceWeight F E = fibreWeight3 F E + min (sliceWeight1 F E) (sliceWeight2 F E) := by
  rfl

/-- Under $w_{\Sigma\mathrm{ss}}(E) \le n - \mu - 1$ and $\mu + 1 < n$, the fibre weight satisfies
$w_{\mathrm{fs}_3}(E) \le n - \mu - 2$. -/
lemma fibreWeight3_le_sub_two_of_sumSliceWeight_le [FiniteDimensional F L]
    {n μ : ℕ} (hμ : μ + 1 < n)
    {E : Matrix (Fin n) (Fin n) L} (hsum : sumSliceWeight F E ≤ n - μ - 1) :
    fibreWeight3 F E ≤ n - μ - 2 := by
  by_cases hE : E = 0
  · subst hE
    rw [fibreWeight3_zero]
    exact Nat.zero_le _
  · have h1 : sliceWeight1 F E ≠ 0 := mt (sliceWeight1_eq_zero_iff E).mp hE
    have h2 : sliceWeight2 F E ≠ 0 := mt (sliceWeight2_eq_zero_iff E).mp hE
    have hmin_pos : 1 ≤ min (sliceWeight1 F E) (sliceWeight2 F E) := by omega
    rw [sumSliceWeight_def] at hsum
    omega

end SumSliceWeightSection

section RadicalCriterionCorollaries

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- Helper form of **Corollary 4.10**: at
$t = w_{\mathrm{fs}_3}(E)$, if $w_{\Sigma\mathrm{ss}}(E) \le n - \mu - 1$, then every solution
$(V, N)$ of Problem 4.7 satisfies $V \circ f = N$. -/
theorem decodingConditionRadical_at_fibreWeight3 {n μ : ℕ} (hμ : μ + 1 < n)
    (α : Module.Basis (Fin n) F L) {f : BilinearizedPoly L}
    (hf : f.support ⊆ embedNat (finIic (n := n) μ ×ˢ finIic (n := n) μ))
    {E : Matrix (Fin n) (Fin n) L} (hsum : sumSliceWeight F E ≤ n - μ - 1)
    {V : LinearizedPoly L} {N : BilinearizedPoly L}
    (hsol : IsRadicalProbSol F α (finIic (n := n) μ ×ˢ finIic (n := n) μ)
      (fibreWeight3 F E) (Matrix.of (fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂)) + E) V N) :
    compBivar F V f = N := by
  rw [sumSliceWeight_def] at hsum
  have hΘ : n - μ - 1 - fibreWeight3 F E ≤ n - μ - 1 := Nat.sub_le _ _
  have hmin : min (sliceWeight1 F E) (sliceWeight2 F E) ≤ n - μ - 1 - fibreWeight3 F E := by omega
  have ht : n - μ - 1 - (n - μ - 1 - fibreWeight3 F E) = fibreWeight3 F E := by omega
  rw [← ht] at hsol
  exact radicalCriterion hμ hΘ α hf hmin hsol

/-- **Corollary 4.10 (`\label{corol:DecodingConditionRadical}`, Equation (11))**: If
$w_{\Sigma\mathrm{ss}}(E) \le n - \mu - 1$, then there exists $t \in \llbracket 0, n-1 \rrbracket$
such that every solution $(V, N)$ of Problem 4.7 with parameters $(\mathcal{S}, t, C + E)$ satisfies
$V \circ f = N$. -/
theorem decodingConditionRadical {n μ : ℕ} (hμ : μ + 1 < n)
    (α : Module.Basis (Fin n) F L) {f : BilinearizedPoly L}
    (hf : f.support ⊆ embedNat (finIic (n := n) μ ×ˢ finIic (n := n) μ))
    {E : Matrix (Fin n) (Fin n) L} (hsum : sumSliceWeight F E ≤ n - μ - 1) :
    ∃ t : ℕ, t < n ∧ ∀ V N,
      IsRadicalProbSol F α (finIic (n := n) μ ×ˢ finIic (n := n) μ) t
        (Matrix.of (fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂)) + E) V N →
      compBivar F V f = N := by
  have hlt : fibreWeight3 F E < n := by
    rw [sumSliceWeight_def] at hsum
    omega
  exact ⟨fibreWeight3 F E, hlt, fun _ _ hsol ↦
    decodingConditionRadical_at_fibreWeight3 hμ α hf hsum hsol⟩

end RadicalCriterionCorollaries

/-! ### Interpolation Existence, Algorithm 3, Corollary 4.11, and Algorithm 4 -/

section PolyToLinearized

variable {F L : Type*} [Field F] [Fintype F] [Semiring L]

variable (F) in
/-- Conversion from a $q$-linearised `Polynomial L` (with nonzero terms in degrees $q^\ell$) to a
`LinearizedPoly L` storing the coefficient of $X^{q^\ell}$ at index $\ell$. -/
noncomputable def polyToLinearizedPoly (P : Polynomial L) : LinearizedPoly L :=
  Finsupp.onFinset (Finset.range (P.natDegree + 1))
    (fun ℓ ↦ P.coeff (Fintype.card F ^ ℓ))
    (fun _ℓ hℓ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans
      (Nat.lt_pow_self Fintype.one_lt_card).le
      (Polynomial.le_natDegree_of_ne_zero hℓ))))

/-- Defining equation for `polyToLinearizedPoly`. -/
theorem polyToLinearizedPoly_def (P : Polynomial L) :
    polyToLinearizedPoly F P = Finsupp.onFinset (Finset.range (P.natDegree + 1))
      (fun ℓ ↦ P.coeff (Fintype.card F ^ ℓ))
      (fun _ℓ hℓ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans
        (Nat.lt_pow_self Fintype.one_lt_card).le
        (Polynomial.le_natDegree_of_ne_zero hℓ)))) := by
  rfl

@[simp, grind =] lemma polyToLinearizedPoly_apply (P : Polynomial L) (ℓ : ℕ) :
    polyToLinearizedPoly F P ℓ = P.coeff (Fintype.card F ^ ℓ) := by
  rfl

end PolyToLinearized

section RadicalAlgorithms

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

private lemma evalUniLinearMap_polyToLinearizedPoly {P : Polynomial L}
    (hP : P.IsQLinearized (Fintype.card F)) (z : L) :
    evalUniLinearMap F (polyToLinearizedPoly F P) z = P.eval z := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  rw [evalUniLinearMap_apply, Polynomial.eval_eq_sum]
  have hsupp_V : (polyToLinearizedPoly F P).support ⊆ Finset.range (P.natDegree + 1) :=
    Finsupp.support_onFinset_subset
  rw [Finset.sum_subset hsupp_V (fun ℓ _ hnot ↦ by
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]
  have hinj : Function.Injective (fun ℓ : ℕ ↦ q ^ ℓ) := Nat.pow_right_injective hq
  have himg :
      (∑ ℓ ∈ Finset.range (P.natDegree + 1),
        polyToLinearizedPoly F P ℓ * z ^ (q ^ ℓ)) =
      ∑ m ∈ (Finset.range (P.natDegree + 1)).image (fun ℓ ↦ q ^ ℓ),
        P.coeff m * z ^ m := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [polyToLinearizedPoly_apply]
  rw [himg]
  have hsupp_P : P.support ⊆ (Finset.range (P.natDegree + 1)).image (fun ℓ ↦ q ^ ℓ) := by
    intro m hm
    obtain ⟨ℓ, rfl⟩ := hP m (Polynomial.mem_support_iff.mp hm)
    refine Finset.mem_image.mpr ⟨ℓ, Finset.mem_range.mpr ?_, rfl⟩
    have hlt : ℓ < q ^ ℓ := Nat.lt_pow_self hq
    have hle : q ^ ℓ ≤ P.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hm)
    omega
  symm
  exact Finset.sum_subset hsupp_P (fun m _ hm ↦ by
    simp only [Polynomial.notMem_support_iff.mp hm, zero_mul])

/-- Existence of a non-zero linearised $q$-polynomial of $q$-degree equal to $w_{\mathrm{fs}_3}(E)$
vanishing on every entry of $E$ (constructed from the subspace polynomial of
$\mathrm{entrySpan}_F(E)$). -/
theorem exists_nonzero_annihilating_linearizedPoly {n : ℕ} (E : Matrix (Fin n) (Fin n) L) :
    ∃ V : LinearizedPoly L, V ≠ 0 ∧ V.support ⊆ Finset.Iic (fibreWeight3 F E) ∧
      qDeg V = fibreWeight3 F E ∧
      ∀ i₁ i₂ : Fin n, evalUniLinearMap F V (E i₁ i₂) = 0 := by
  let W : Submodule F L := entrySpan F E
  have : Module.Finite F (Submodule.span F (Set.range fun p : Fin n × Fin n ↦ E p.1 p.2)) :=
    Module.Finite.span_of_finite F (Set.finite_range _)
  have hW_fin : Module.Finite F W :=
    Module.Finite.equiv (LinearEquiv.ofEq _ _ (entrySpan_def F E)).symm
  let P : Polynomial L := W.subspacePolynomial
  have hP_lin : P.IsQLinearized (Fintype.card F) := by
    rw [← Nat.card_eq_fintype_card]
    exact Submodule.isQLinearized_subspacePolynomial W
  have hP_deg : P.natDegree = Fintype.card F ^ fibreWeight3 F E := by
    dsimp only [P]
    rw [Submodule.natDegree_subspacePolynomial, Nat.card_eq_fintype_card, fibreWeight3_def]
  let V : LinearizedPoly L := polyToLinearizedPoly F P
  have hV_supp : V.support ⊆ Finset.Iic (fibreWeight3 F E) := by
    intro ℓ hℓ
    rw [Finset.mem_Iic]
    have hcoeff : P.coeff (Fintype.card F ^ ℓ) ≠ 0 := by
      simpa [V, polyToLinearizedPoly_apply] using Finsupp.mem_support_iff.mp hℓ
    have hle : Fintype.card F ^ ℓ ≤ Fintype.card F ^ fibreWeight3 F E := by
      rw [← hP_deg]
      exact Polynomial.le_natDegree_of_ne_zero hcoeff
    exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hle
  have hV_top : fibreWeight3 F E ∈ V.support := by
    rw [Finsupp.mem_support_iff, polyToLinearizedPoly_apply, ← hP_deg]
    have hlead : P.coeff P.natDegree = 1 := (Submodule.monic_subspacePolynomial W).leadingCoeff
    rw [hlead]
    exact one_ne_zero
  have hV_ne : V ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨fibreWeight3 F E, hV_top⟩
  have hV_qDeg : qDeg V = fibreWeight3 F E := by
    rw [qDeg_def]
    exact le_antisymm
      (Finset.sup_le fun ℓ hℓ ↦ Finset.mem_Iic.mp (hV_supp hℓ))
      (Finset.le_sup (f := id) hV_top)
  refine ⟨V, hV_ne, hV_supp, hV_qDeg, fun i₁ i₂ ↦ ?_⟩
  rw [evalUniLinearMap_polyToLinearizedPoly hP_lin]
  refine (Submodule.eval_subspacePolynomial_eq_zero_iff W).mpr ?_
  dsimp only [W]
  rw [entrySpan_def]
  exact Submodule.subset_span ⟨(i₁, i₂), rfl⟩

/-- Existence of a non-zero solution $(V, V \circ f)$ of Problem 4.7 whenever
$w_{\mathrm{fs}_3}(E) \le t$. -/
theorem exists_nonzero_sol_of_fibreWeight3_le {n : ℕ}
    (α : Module.Basis (Fin n) F L) {S : Finset (Fin n × Fin n)} {t : ℕ}
    {f : BilinearizedPoly L} (hf : f.support ⊆ embedNat S)
    {E : Matrix (Fin n) (Fin n) L} (hwt : fibreWeight3 F E ≤ t) :
    ∃ V : LinearizedPoly L, ∃ N : BilinearizedPoly L,
      V ≠ 0 ∧ IsRadicalProbSol F α S t
        (Matrix.of (fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂)) + E) V N := by
  obtain ⟨V, hV_ne, hV_supp, _, hV_van⟩ := exists_nonzero_annihilating_linearizedPoly (F := F) E
  have hV_Iic : V.support ⊆ Finset.Iic t := fun ℓ hℓ ↦
    Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp (hV_supp hℓ)) hwt)
  refine ⟨V, compBivar F V f, hV_ne, hV_Iic, supp_compBivar_subset hV_Iic hf, fun i₁ i₂ ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.of_apply, map_add, hV_van i₁ i₂, add_zero,
    evalBilinear_compBivar]

variable (F) in
/-- **Algorithm 3**: Radical decoding with specified fibre weight
$t$, picking any non-zero solution $(V, N)$ of Problem 4.7 for $\mathcal{S} = \llbracket 0, \mu
\rrbracket^2$ and factoring $N = V \circ f$ via Algorithm 8 (`algLeftFactor`). -/
noncomputable def algRadicalDecWithWeight {n : ℕ}
    (α : Module.Basis (Fin n) F L) (μ t : ℕ)
    (R : Matrix (Fin n) (Fin n) L) : Option (Matrix (Fin n) (Fin n) L) :=
  have : FiniteDimensional F L := Module.Finite.of_basis α
  let S := finIic (n := n) μ ×ˢ finIic (n := n) μ
  let _ := Classical.propDecidable
  if h : ∃ V : LinearizedPoly L, ∃ N : BilinearizedPoly L,
      V ≠ 0 ∧ IsRadicalProbSol F α S t R V N then
    let V := h.choose
    let N := h.choose_spec.choose
    let f := algLeftFactor F (embedNat S) V N
    some (Matrix.of fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂))
  else none

/-- Defining equation for `algRadicalDecWithWeight`. -/
theorem algRadicalDecWithWeight_def {n : ℕ}
    (α : Module.Basis (Fin n) F L) (μ t : ℕ) (R : Matrix (Fin n) (Fin n) L) :
    algRadicalDecWithWeight F α μ t R =
      have : FiniteDimensional F L := Module.Finite.of_basis α
      let S := finIic (n := n) μ ×ˢ finIic (n := n) μ
      let _ := Classical.propDecidable
      if h : ∃ V : LinearizedPoly L, ∃ N : BilinearizedPoly L,
          V ≠ 0 ∧ IsRadicalProbSol F α S t R V N then
        let V := h.choose
        let N := h.choose_spec.choose
        let f := algLeftFactor F (embedNat S) V N
        some (Matrix.of fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂))
      else none := by
  rfl

/-- **Soundness of Algorithm 3**: if $\mu + 1 < n$, $t \le n - \mu
- 1$, $w_{\mathrm{fs}_3}(E) \le t$, and $\min(w_{\mathrm{ss}_1}(E), w_{\mathrm{ss}_2}(E)) \le
n - \mu - 1 - t$, then `algRadicalDecWithWeight` recovers $C = \mathrm{ev}_\alpha(f)$. -/
theorem algRadicalDecWithWeight_eq_some {n μ t : ℕ} (hμ : μ + 1 < n) (ht : t ≤ n - μ - 1)
    (α : Module.Basis (Fin n) F L) {f : BilinearizedPoly L}
    (hf : f.support ⊆ embedNat (finIic (n := n) μ ×ˢ finIic (n := n) μ))
    {E : Matrix (Fin n) (Fin n) L} (hwt : fibreWeight3 F E ≤ t)
    (hmin : min (sliceWeight1 F E) (sliceWeight2 F E) ≤ n - μ - 1 - t) :
    let C : Matrix (Fin n) (Fin n) L := Matrix.of fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂)
    algRadicalDecWithWeight F α μ t (C + E) = some C := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  intro C
  set S : Finset (Fin n × Fin n) := finIic (n := n) μ ×ˢ finIic (n := n) μ
  have hex : ∃ V : LinearizedPoly L, ∃ N : BilinearizedPoly L,
      V ≠ 0 ∧ IsRadicalProbSol F α S t (C + E) V N :=
    exists_nonzero_sol_of_fibreWeight3_le α hf hwt
  rw [algRadicalDecWithWeight]
  split_ifs with h
  · let V := h.choose
    let N := h.choose_spec.choose
    have hV_ne : V ≠ 0 := h.choose_spec.choose_spec.1
    have hsol : IsRadicalProbSol F α S t (C + E) V N := h.choose_spec.choose_spec.2
    have hΘ : n - μ - 1 - t ≤ n - μ - 1 := Nat.sub_le _ _
    have hrad_t : n - μ - 1 - (n - μ - 1 - t) = t := by omega
    rw [← hrad_t] at hsol
    have hcomp : compBivar F V f = N := radicalCriterion hμ hΘ α hf hmin hsol
    change some (Matrix.of fun i₁ i₂ ↦
      evalBilinear F (algLeftFactor F (embedNat S) V N) (α i₁) (α i₂)) = some C
    rw [← hcomp, algLeftFactor_compBivar (embedNat S) hV_ne hf]
  · exact False.elim (h hex)

/-- When $\mu + t < n$, any non-zero solution $(V, N)$ of Problem 4.7 satisfies $V \ne 0$. -/
theorem sol_ne_zero_iff_fst_ne_zero {n μ t : ℕ} (hμt : μ + t < n)
    (α : Module.Basis (Fin n) F L) (R : Matrix (Fin n) (Fin n) L)
    {V : LinearizedPoly L} {N : BilinearizedPoly L}
    (hsol : IsRadicalProbSol F α (finIic (n := n) μ ×ˢ finIic (n := n) μ) t R V N) :
    (V ≠ 0 ∨ N ≠ 0) ↔ V ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro (hV | hN)
    · exact hV
    · intro hV0
      apply hN
      rcases hsol with ⟨_, hN_supp, heval⟩
      have hN_lt : ∀ s ∈ N.support, s.1 < n ∧ s.2 < n := fun s hs ↦ by
        rcases mem_diagSetAdd.mp (hN_supp hs) with ⟨i, hi, r, hr, hshift⟩
        rw [embedNat_finIic_prod (by omega : μ < n), Finset.mem_product, Finset.mem_Iic,
          Finset.mem_Iic] at hi
        have hr_le : r ≤ t := Finset.mem_Iic.mp hr
        have hs1 : s.1 = i.1 + r := by rw [← hshift, diagShift_apply]
        have hs2 : s.2 = i.2 + r := by rw [← hshift, diagShift_apply]
        exact ⟨by omega, by omega⟩
      refine eq_zero_of_evalBilinear_eq_zero α hN_lt fun i₁ i₂ ↦ ?_
      rw [← heval i₁ i₂, hV0, evalUniLinearMap_zero, LinearMap.zero_apply]
  · exact Or.inl

/-- **Corollary 4.11 (`\label{corol:findsmallestsupport}`, part 1)**: Assuming
$w_{\Sigma\mathrm{ss}}(E) \le n - \mu - 1$, $\mu + 1 < n$, and $t \le n - \mu - 2$, Problem 4.7
with parameters $(\mathcal{S}, t, C + E)$ admits a non-zero solution $(V, N)$ if and only if
$w_{\mathrm{fs}_3}(E) \le t$. -/
theorem exists_nonzero_radicalProbSol_iff {n μ t : ℕ} (hμ : μ + 1 < n) (ht : t ≤ n - μ - 2)
    (α : Module.Basis (Fin n) F L) {f : BilinearizedPoly L}
    (hf : f.support ⊆ embedNat (finIic (n := n) μ ×ˢ finIic (n := n) μ))
    {E : Matrix (Fin n) (Fin n) L} (hsum : sumSliceWeight F E ≤ n - μ - 1) :
    let C : Matrix (Fin n) (Fin n) L := Matrix.of fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂)
    (∃ V : LinearizedPoly L, ∃ N : BilinearizedPoly L,
      (V ≠ 0 ∨ N ≠ 0) ∧
        IsRadicalProbSol F α (finIic (n := n) μ ×ˢ finIic (n := n) μ) t (C + E) V N) ↔
      fibreWeight3 F E ≤ t := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  intro C
  constructor
  · rintro ⟨V, N, hnz, hsol⟩
    have hV_ne : V ≠ 0 := (sol_ne_zero_iff_fst_ne_zero (by omega) α (C + E) hsol).mp hnz
    by_contra hnot
    have hlt : t < fibreWeight3 F E := lt_of_not_ge hnot
    have hE_ne : E ≠ 0 := by
      intro hE0
      subst hE0
      rw [fibreWeight3_zero] at hlt
      exact Nat.not_lt_zero t hlt
    rw [sumSliceWeight_def] at hsum
    have hΘ : n - μ - 1 - t ≤ n - μ - 1 := Nat.sub_le _ _
    have hmin : min (sliceWeight1 F E) (sliceWeight2 F E) ≤ n - μ - 1 - t := by omega
    have hrad_t : n - μ - 1 - (n - μ - 1 - t) = t := by omega
    have hsol' := hsol
    rw [← hrad_t] at hsol'
    have hcomp : compBivar F V f = N := radicalCriterion hμ hΘ α hf hmin hsol'
    have hV_van : ∀ i₁ i₂ : Fin n, evalUniLinearMap F V (E i₁ i₂) = 0 := by
      intro i₁ i₂
      have hev := hsol.2.2 i₁ i₂
      dsimp only [C] at hev
      rw [Matrix.add_apply, Matrix.of_apply, map_add, ← hcomp, evalBilinear_compBivar] at hev
      exact add_left_cancel (hev.trans (add_zero _).symm)
    have hsub : entrySpan F E ≤ LinearMap.ker (evalUniLinearMap F V) := by
      rw [entrySpan_def, Submodule.span_le]
      rintro _ ⟨⟨i₁, i₂⟩, rfl⟩
      exact hV_van i₁ i₂
    have hfw : fibreWeight3 F E ≤ qDeg V := by
      rw [fibreWeight3_def]
      exact le_trans (Submodule.finrank_mono hsub) (finrank_ker_evalUniLinearMap_le_qDeg V hV_ne)
    have hqdeg_le : qDeg V ≤ t := by
      rw [qDeg_def, Finset.sup_le_iff]
      intro ℓ hℓ
      exact Finset.mem_Iic.mp (hsol.1 hℓ)
    omega
  · intro hle
    obtain ⟨V, N, hV_ne, hsol⟩ := exists_nonzero_sol_of_fibreWeight3_le α hf hle
    exact ⟨V, N, Or.inl hV_ne, hsol⟩

/-- **Corollary 4.11 (`\label{corol:findsmallestsupport}`, part 2)**: If $(V, N)$ is a non-zero
solution of Problem 4.7 with minimal $q$-degree / support parameter $\delta \le n - \mu - 2$, then
$\delta = w_{\mathrm{fs}_3}(E)$ and $V \circ f = N$. -/
theorem compBivar_eq_of_minimal_deg {n μ δ : ℕ} (hμ : μ + 1 < n) (hδ : δ ≤ n - μ - 2)
    (α : Module.Basis (Fin n) F L) {f : BilinearizedPoly L}
    (hf : f.support ⊆ embedNat (finIic (n := n) μ ×ˢ finIic (n := n) μ))
    {E : Matrix (Fin n) (Fin n) L} (hsum : sumSliceWeight F E ≤ n - μ - 1)
    {V : LinearizedPoly L} {N : BilinearizedPoly L} (hnz : V ≠ 0 ∨ N ≠ 0)
    (hsol : IsRadicalProbSol F α (finIic (n := n) μ ×ˢ finIic (n := n) μ) δ
      (Matrix.of (fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂)) + E) V N)
    (hmin_δ : ∀ δ' < δ, ¬ ∃ V' N', (V' ≠ 0 ∨ N' ≠ 0) ∧
      IsRadicalProbSol F α (finIic (n := n) μ ×ˢ finIic (n := n) μ) δ'
        (Matrix.of (fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂)) + E) V' N') :
    δ = fibreWeight3 F E ∧ compBivar F V f = N := by
  have hge : fibreWeight3 F E ≤ δ :=
    (exists_nonzero_radicalProbSol_iff hμ hδ α hf hsum).mp ⟨V, N, hnz, hsol⟩
  have hle : δ ≤ fibreWeight3 F E := by
    by_contra hnot
    have hlt : fibreWeight3 F E < δ := lt_of_not_ge hnot
    obtain ⟨V', N', hV', hsol'⟩ := exists_nonzero_sol_of_fibreWeight3_le α hf (le_refl _)
    exact hmin_δ (fibreWeight3 F E) hlt ⟨V', N', Or.inl hV', hsol'⟩
  have hEq : δ = fibreWeight3 F E := le_antisymm hle hge
  refine ⟨hEq, ?_⟩
  subst hEq
  exact decodingConditionRadical_at_fibreWeight3 hμ α hf hsum hsol

variable (F) in
/-- **Algorithm 4**: Adaptive radical decoding without prior
knowledge of $w_{\mathrm{fs}_3}(E)$, finding the least $\delta \ge 0$ for which Problem 4.7 has a
non-zero solution and recovering $f$ via Algorithm 8 (`algLeftFactor`). -/
noncomputable def algRadicalDec {n : ℕ}
    (α : Module.Basis (Fin n) F L) (μ : ℕ)
    (R : Matrix (Fin n) (Fin n) L) : Option (Matrix (Fin n) (Fin n) L) :=
  have : FiniteDimensional F L := Module.Finite.of_basis α
  let S := finIic (n := n) μ ×ˢ finIic (n := n) μ
  if μ + 1 < n then
    let _ := Classical.propDecidable
    if h : ∃ V : LinearizedPoly L, ∃ N : BilinearizedPoly L,
        (V ≠ 0 ∨ N ≠ 0) ∧ IsRadicalProbSol F α S (n - μ - 2) R V N then
      let P := fun δ : ℕ ↦ ∃ V : LinearizedPoly L, ∃ N : BilinearizedPoly L,
        (V ≠ 0 ∨ N ≠ 0) ∧ IsRadicalProbSol F α S δ R V N
      have hex : ∃ δ : ℕ, P δ := ⟨n - μ - 2, h⟩
      have hspec := Nat.find_spec hex
      let V := hspec.choose
      let N := hspec.choose_spec.choose
      let f := algLeftFactor F (embedNat S) V N
      some (Matrix.of fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂))
    else none
  else none

/-- Defining equation for `algRadicalDec`. -/
theorem algRadicalDec_def {n : ℕ}
    (α : Module.Basis (Fin n) F L) (μ : ℕ) (R : Matrix (Fin n) (Fin n) L) :
    algRadicalDec F α μ R =
      have : FiniteDimensional F L := Module.Finite.of_basis α
      let S := finIic (n := n) μ ×ˢ finIic (n := n) μ
      if μ + 1 < n then
        let _ := Classical.propDecidable
        if h : ∃ V : LinearizedPoly L, ∃ N : BilinearizedPoly L,
            (V ≠ 0 ∨ N ≠ 0) ∧ IsRadicalProbSol F α S (n - μ - 2) R V N then
          let P := fun δ : ℕ ↦ ∃ V : LinearizedPoly L, ∃ N : BilinearizedPoly L,
            (V ≠ 0 ∨ N ≠ 0) ∧ IsRadicalProbSol F α S δ R V N
          have hex : ∃ δ : ℕ, P δ := ⟨n - μ - 2, h⟩
          have hspec := Nat.find_spec hex
          let V := hspec.choose
          let N := hspec.choose_spec.choose
          let f := algLeftFactor F (embedNat S) V N
          some (Matrix.of fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂))
        else none
      else none := by
  rfl

/-- **Soundness of Algorithm 4**: whenever $\mu + 1 < n$ and
$w_{\Sigma\mathrm{ss}}(E) \le n - \mu - 1$, `algRadicalDec` recovers $C = \mathrm{ev}_\alpha(f)$. -/
theorem algRadicalDec_eq_some {n μ : ℕ} (hμ : μ + 1 < n)
    (α : Module.Basis (Fin n) F L) {f : BilinearizedPoly L}
    (hf : f.support ⊆ embedNat (finIic (n := n) μ ×ˢ finIic (n := n) μ))
    {E : Matrix (Fin n) (Fin n) L} (hsum : sumSliceWeight F E ≤ n - μ - 1) :
    let C : Matrix (Fin n) (Fin n) L := Matrix.of fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂)
    algRadicalDec F α μ (C + E) = some C := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  intro C
  set S : Finset (Fin n × Fin n) := finIic (n := n) μ ×ˢ finIic (n := n) μ
  have hfw_le : fibreWeight3 F E ≤ n - μ - 2 :=
    fibreWeight3_le_sub_two_of_sumSliceWeight_le hμ hsum
  have hex : ∃ V : LinearizedPoly L, ∃ N : BilinearizedPoly L,
      (V ≠ 0 ∨ N ≠ 0) ∧ IsRadicalProbSol F α S (n - μ - 2) (C + E) V N := by
    obtain ⟨V, N, hV, hsol⟩ := exists_nonzero_sol_of_fibreWeight3_le α hf hfw_le
    exact ⟨V, N, Or.inl hV, hsol⟩
  rw [algRadicalDec]
  dsimp only
  rw [ite_eq_left hμ, dite_eq_left hex]
  let P := fun δ : ℕ ↦ ∃ V : LinearizedPoly L, ∃ N : BilinearizedPoly L,
    (V ≠ 0 ∨ N ≠ 0) ∧ IsRadicalProbSol F α S δ (C + E) V N
  have hexP : ∃ δ : ℕ, P δ := ⟨n - μ - 2, hex⟩
  set δ := Nat.find hexP
  have hδ_le : δ ≤ n - μ - 2 := Nat.find_le hex
  have hspec := Nat.find_spec hexP
  let V := hspec.choose
  let N := hspec.choose_spec.choose
  have hnz : V ≠ 0 ∨ N ≠ 0 := hspec.choose_spec.choose_spec.1
  have hsol : IsRadicalProbSol F α S δ (C + E) V N := hspec.choose_spec.choose_spec.2
  have hmin : ∀ δ' < δ, ¬ P δ' := fun δ' hlt ↦ Nat.find_min hexP hlt
  have ⟨hEq, hcomp⟩ := compBivar_eq_of_minimal_deg hμ hδ_le α hf hsum hnz hsol hmin
  have hV_ne : V ≠ 0 :=
    (sol_ne_zero_iff_fst_ne_zero (by omega) α (C + E) hsol).mp hnz
  change some (Matrix.of fun i₁ i₂ ↦
    evalBilinear F (algLeftFactor F (embedNat S) V N) (α i₁) (α i₂)) = some C
  rw [← hcomp, algLeftFactor_compBivar (embedNat S) hV_ne hf]

end RadicalAlgorithms

/-! ### Subsection 4.4: Extended-Radius Criterion, Lemma 4.13, and Dimension Bound -/

section FurtherComments

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

variable (F) in
/-- Entrywise evaluation $V(E) := (V(E_{i_1, i_2}))_{i_1, i_2}$ of a linearised polynomial
$V(Z) \in \mathscr{M}_{q, L}[Z]$ on a matrix $E \in L^{n \times n}$ (Subsection 4.4, line 1240). -/
noncomputable def evalLinearizedMatrix {n : ℕ} (V : LinearizedPoly L)
    (E : Matrix (Fin n) (Fin n) L) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i₁ i₂ ↦ evalUniLinearMap F V (E i₁ i₂)

/-- Defining equation for `evalLinearizedMatrix`. -/
theorem evalLinearizedMatrix_def {n : ℕ} (V : LinearizedPoly L)
    (E : Matrix (Fin n) (Fin n) L) :
    evalLinearizedMatrix F V E = Matrix.of (fun i₁ i₂ ↦ evalUniLinearMap F V (E i₁ i₂)) := by
  rfl

@[simp, grind =] lemma evalLinearizedMatrix_apply {n : ℕ} (V : LinearizedPoly L)
    (E : Matrix (Fin n) (Fin n) L) (i₁ i₂ : Fin n) :
    evalLinearizedMatrix F V E i₁ i₂ = evalUniLinearMap F V (E i₁ i₂) := by
  rfl

@[simp] lemma evalLinearizedMatrix_zero_left {n : ℕ} (E : Matrix (Fin n) (Fin n) L) :
    evalLinearizedMatrix F 0 E = 0 := by
  ext i₁ i₂
  simp

lemma evalLinearizedMatrix_add_left {n : ℕ} (V₁ V₂ : LinearizedPoly L)
    (E : Matrix (Fin n) (Fin n) L) :
    evalLinearizedMatrix F (V₁ + V₂) E =
      evalLinearizedMatrix F V₁ E + evalLinearizedMatrix F V₂ E := by
  ext i₁ i₂
  simp [evalUniLinearMap_add]

lemma evalLinearizedMatrix_smul_left {n : ℕ} (c : L) (V : LinearizedPoly L)
    (E : Matrix (Fin n) (Fin n) L) :
    evalLinearizedMatrix F (c • V) E = c • evalLinearizedMatrix F V E := by
  ext i₁ i₂
  rw [evalLinearizedMatrix_apply, Matrix.smul_apply, smul_eq_mul, evalLinearizedMatrix_apply,
    evalUniLinearMap_smul]

variable (F) in
/-- **Equation (13)**: The error-evaluation subspace
$\mathcal{V}_{t, E} := \{V(E) \mid V \in \mathscr{M}_{q, L}[Z],\; q\text{-}\deg V \le t\} \le
L^{n \times n}$. -/
noncomputable def errorPolyEvalSubmodule {n : ℕ} (t : ℕ) (E : Matrix (Fin n) (Fin n) L) :
    Submodule L (Matrix (Fin n) (Fin n) L) where
  carrier := {M | ∃ V : LinearizedPoly L, V.support ⊆ Finset.Iic t ∧
    evalLinearizedMatrix F V E = M}
  add_mem' := by
    rintro _ _ ⟨V₁, h₁, rfl⟩ ⟨V₂, h₂, rfl⟩
    refine ⟨V₁ + V₂, Finset.Subset.trans Finsupp.support_add (Finset.union_subset h₁ h₂), ?_⟩
    exact evalLinearizedMatrix_add_left (F := F) V₁ V₂ E
  zero_mem' := ⟨0, by simp, evalLinearizedMatrix_zero_left (F := F) E⟩
  smul_mem' := by
    rintro c _ ⟨V, hV, rfl⟩
    refine ⟨c • V, Finset.Subset.trans Finsupp.support_smul hV, ?_⟩
    exact evalLinearizedMatrix_smul_left (F := F) c V E

/-- Carrier set characterization for `errorPolyEvalSubmodule`. -/
theorem coe_errorPolyEvalSubmodule {n : ℕ} (t : ℕ) (E : Matrix (Fin n) (Fin n) L) :
    (errorPolyEvalSubmodule F t E : Set (Matrix (Fin n) (Fin n) L)) =
      {M | ∃ V : LinearizedPoly L, V.support ⊆ Finset.Iic t ∧
        evalLinearizedMatrix F V E = M} := by
  rfl

@[simp, grind =] lemma mem_errorPolyEvalSubmodule {n : ℕ} (t : ℕ)
    (E M : Matrix (Fin n) (Fin n) L) :
    M ∈ errorPolyEvalSubmodule F t E ↔
      ∃ V : LinearizedPoly L, V.support ⊆ Finset.Iic t ∧ evalLinearizedMatrix F V E = M := by
  rfl

/-- **Lemma 4.13 (Equation (14), lines 1245–1255)**: If
$\mathcal{C}_\alpha(\mathcal{S} + \llbracket 0, t \rrbracket) \cap \mathcal{V}_{t, E} = \{0\}$,
then every solution $(V, N)$ of Problem 4.7 with parameters $(\mathcal{S}, t, C + E)$ satisfies
$V(E) = 0$. -/
theorem evalLinearizedMatrix_eq_zero_of_disjoint {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {S : Finset (Fin n × Fin n)} {t : ℕ}
    (hbound : ∀ s ∈ S, s.1.1 + t < n ∧ s.2.1 + t < n)
    {C E : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α S)
    (hdisj : evalRothCode α (diagSetAddFin n S t) ⊓ errorPolyEvalSubmodule F t E = ⊥)
    {V : LinearizedPoly L} {N : BilinearizedPoly L}
    (hsol : IsRadicalProbSol F α S t (C + E) V N) :
    evalLinearizedMatrix F V E = 0 := by
  rcases hsol with ⟨hV, hN, heval⟩
  have hVC_mem : evalLinearizedMatrix F V C ∈ evalRothCode α (diagSetAddFin n S t) := by
    rw [evalRothCode_def, Submodule.mem_map] at hC
    obtain ⟨q, hq, hqC⟩ := hC
    change quotEvalEquiv α q = C at hqC
    let f : BilinearizedPoly L := ∑ p ∈ quotSupp q,
      Finsupp.single (p.1.1, p.2.1) ((quotBasis L n).repr q p)
    have hf_supp : f.support ⊆ embedNat S := by
      have hq_supp : quotSupp q ⊆ S := (mem_polyRothCode S q).mp hq
      intro s hs
      have hs' : s ∈ (quotSupp q).image (fun p : Fin n × Fin n ↦ (p.1.1, p.2.1)) := by
        by_contra hnot
        apply Finsupp.mem_support_iff.mp hs
        dsimp only [f]
        rw [finsupp_sum_apply]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finsupp.single_apply, ite_eq_right_iff]
        intro hEq
        exact False.elim (hnot (Finset.mem_image.mpr ⟨p, hp, hEq⟩))
      rcases Finset.mem_image.mp hs' with ⟨p, hp, rfl⟩
      exact (mem_embedNat S _).mpr ⟨p, hq_supp hp, rfl⟩
    have hf_eval : ∀ i₁ i₂ : Fin n,
        C i₁ i₂ = evalBilinear F f (α i₁) (α i₂) := by
      have hq_eq : q = Submodule.Quotient.mk f := by
        have hrepr := ((quotBasis L n).sum_repr q).symm
        conv_lhs => rw [hrepr]
        change _ = (subspaceUXY L n).mkQ f
        dsimp only [f]
        rw [map_sum]
        have hsub : quotSupp q ⊆ Finset.univ := Finset.subset_univ _
        symm
        rw [Finset.sum_subset hsub (fun p _ hp ↦ by
          have h0 : (quotBasis L n).repr q p = 0 := Finsupp.notMem_support_iff.mp hp
          rw [h0, Finsupp.single_zero, map_zero])]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change Submodule.Quotient.mk (Finsupp.single (p.1.1, p.2.1) ((quotBasis L n).repr q p)) = _
        conv_rhs =>
          rw [quotBasis_apply, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul,
            mul_one]
      intro i₁ i₂
      rw [← hqC, hq_eq, quotEvalEquiv_mk_apply]
    have hVC_eq : evalLinearizedMatrix F V C =
        Matrix.of fun i₁ i₂ ↦ evalBilinear F (compBivar F V f) (α i₁) (α i₂) := by
      ext i₁ i₂
      simp only [evalLinearizedMatrix_apply, Matrix.of_apply, hf_eval i₁ i₂, evalBilinear_compBivar]
    rw [hVC_eq]
    refine evalBilinear_mem_evalRothCode α ?_
    rw [embedNat_diagSetAddFin_eq hbound]
    exact supp_compBivar_subset hV hf_supp
  have hN_mem : Matrix.of (fun i₁ i₂ ↦ evalBilinear F N (α i₁) (α i₂)) ∈
      evalRothCode α (diagSetAddFin n S t) := by
    refine evalBilinear_mem_evalRothCode α ?_
    rw [embedNat_diagSetAddFin_eq hbound]
    exact hN
  have hVE_eq : evalLinearizedMatrix F V E =
      Matrix.of (fun i₁ i₂ ↦ evalBilinear F N (α i₁) (α i₂)) - evalLinearizedMatrix F V C := by
    ext i₁ i₂
    have hev := heval i₁ i₂
    rw [Matrix.add_apply, map_add] at hev
    simp only [Matrix.sub_apply, Matrix.of_apply, evalLinearizedMatrix_apply]
    exact eq_sub_of_add_eq' hev
  have hVE_roth : evalLinearizedMatrix F V E ∈ evalRothCode α (diagSetAddFin n S t) := by
    rw [hVE_eq]
    exact Submodule.sub_mem _ hN_mem hVC_mem
  have hVE_err : evalLinearizedMatrix F V E ∈ errorPolyEvalSubmodule F t E :=
    (mem_errorPolyEvalSubmodule t E _).mpr ⟨V, hV, rfl⟩
  have hVE_inf : evalLinearizedMatrix F V E ∈
      evalRothCode α (diagSetAddFin n S t) ⊓ errorPolyEvalSubmodule F t E :=
    ⟨hVE_roth, hVE_err⟩
  rwa [hdisj, Submodule.mem_bot] at hVE_inf

/-- **Line 1457**: Cardinality of the shifted square support
$|\llbracket 0, \mu \rrbracket^2 + \llbracket 0, t \rrbracket| = (\mu + 1)^2 + (2\mu + 1)t$. -/
theorem card_sq_diagSetAdd (μ t : ℕ) :
    (diagSetAdd (Finset.Iic μ ×ˢ Finset.Iic μ) (Finset.Iic t)).card =
      (μ + 1) ^ 2 + (2 * μ + 1) * t := by
  let S₀ : Finset (ℕ × ℕ) := Finset.Iic μ ×ˢ Finset.Iic μ
  let D : Finset (ℕ × ℕ) := diagSetAdd S₀ (Finset.Iic t)
  have hsub : S₀ ⊆ D := by
    intro p hp
    rw [mem_diagSetAdd]
    exact ⟨p, hp, 0, Finset.mem_Iic.mpr (Nat.zero_le t), Prod.ext rfl rfl⟩
  have hsplit : D.card = S₀.card + (D \ S₀).card := by
    rw [← Finset.card_sdiff_add_card_inter D S₀, Finset.inter_eq_right.mpr hsub, add_comm]
  have hS₀_card : S₀.card = (μ + 1) ^ 2 := by
    rw [Finset.card_product, Nat.card_Iic]
    ring
  let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦
    if p.2 ≤ μ then (μ + p.1, p.1 + p.2) else (p.1 + (p.2 - (μ + 1)), μ + p.1)
  let B : Finset (ℕ × ℕ) := Finset.Icc 1 t ×ˢ Finset.range (2 * μ + 1)
  have hbij : (D \ S₀).card = B.card := by
    symm
    refine Finset.card_bij (fun p _ ↦ φ p) ?_ ?_ ?_
    · rintro ⟨r, k⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hr, hk⟩
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrt⟩
      have hk_lt : k < 2 * μ + 1 := Finset.mem_range.mp hk
      rw [Finset.mem_sdiff]
      refine ⟨mem_diagSetAdd.mpr ?_, ?_⟩
      · by_cases hle : k ≤ μ
        · refine ⟨(μ, k), Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr le_rfl,
            Finset.mem_Iic.mpr hle⟩, r, Finset.mem_Iic.mpr hrt, ?_⟩
          simp only [φ, hle, ↓reduceIte, diagShift_apply, add_comm r k]
        · refine ⟨(k - (μ + 1), μ), Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (by omega),
            Finset.mem_Iic.mpr le_rfl⟩, r, Finset.mem_Iic.mpr hrt, ?_⟩
          simp only [φ, hle, ↓reduceIte, diagShift_apply, add_comm r (k - (μ + 1))]
      · intro hS
        simp only [S₀, Finset.mem_product, Finset.mem_Iic] at hS
        dsimp only [φ] at hS
        split_ifs at hS <;> omega
    · rintro ⟨r₁, k₁⟩ hp₁ ⟨r₂, k₂⟩ hp₂ hEq
      have hmax1 : max (φ (r₁, k₁)).1 (φ (r₁, k₁)).2 = μ + r₁ := by
        rcases Finset.mem_product.mp hp₁ with ⟨_, hk₁⟩
        have hk₁_lt := Finset.mem_range.mp hk₁
        dsimp only [φ]
        split_ifs <;> omega
      have hmax2 : max (φ (r₂, k₂)).1 (φ (r₂, k₂)).2 = μ + r₂ := by
        rcases Finset.mem_product.mp hp₂ with ⟨_, hk₂⟩
        have hk₂_lt := Finset.mem_range.mp hk₂
        dsimp only [φ]
        split_ifs <;> omega
      have hr : r₁ = r₂ := by
        have hm := congrArg (fun p : ℕ × ℕ ↦ max p.1 p.2) hEq
        omega
      subst hr
      rcases Finset.mem_product.mp hp₁ with ⟨hr₁, hk₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hr₂, hk₂⟩
      have hk₁_lt := Finset.mem_range.mp hk₁
      have hk₂_lt := Finset.mem_range.mp hk₂
      dsimp only [φ] at hEq
      by_cases h1 : k₁ ≤ μ <;> by_cases h2 : k₂ ≤ μ
      · simp only [h1, h2, ↓reduceIte] at hEq
        exact Prod.ext rfl (by have := (Prod.ext_iff.mp hEq).2; omega)
      · simp only [h1, h2, ↓reduceIte] at hEq
        have := (Prod.ext_iff.mp hEq).1
        omega
      · simp only [h1, h2, ↓reduceIte] at hEq
        have := (Prod.ext_iff.mp hEq).1
        omega
      · simp only [h1, h2, ↓reduceIte] at hEq
        exact Prod.ext rfl (by have := (Prod.ext_iff.mp hEq).1; omega)
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_sdiff] at hab
      rcases mem_diagSetAdd.mp hab.1 with ⟨⟨i₁, i₂⟩, hi, s, hs, hshift⟩
      simp only [S₀, Finset.mem_product, Finset.mem_Iic] at hi hab
      have hs_le : s ≤ t := Finset.mem_Iic.mp hs
      have ha_eq : i₁ + s = a := by
        simpa [diagShift_apply] using congrArg Prod.fst hshift
      have hb_eq : i₂ + s = b := by
        simpa [diagShift_apply] using congrArg Prod.snd hshift
      have hmax_gt : μ < max a b := by
        by_contra hle
        exact hab.2 ⟨by omega, by omega⟩
      let r : ℕ := max a b - μ
      have hr_mem : r ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hrs : r ≤ s := by omega
      by_cases hle : b ≤ a
      · refine ⟨(r, b - r), Finset.mem_product.mpr ⟨hr_mem, Finset.mem_range.mpr (by omega)⟩, ?_⟩
        have hbr : b - r ≤ μ := by omega
        simp only [φ, hbr, ↓reduceIte]
        exact Prod.ext (by omega) (by omega)
      · refine ⟨(r, (μ + 1) + (a - r)),
          Finset.mem_product.mpr ⟨hr_mem, Finset.mem_range.mpr (by omega)⟩, ?_⟩
        have hnot : ¬ (μ + 1) + (a - r) ≤ μ := by omega
        simp only [φ, hnot, ↓reduceIte]
        exact Prod.ext (by omega) (by omega)
  have hB_card : B.card = (2 * μ + 1) * t := by
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel, mul_comm]
  rw [hsplit, hS₀_card, hbij, hB_card]

/-- **Equation (15) (line 1264)**: For $\mu \in \llbracket 0, n-2 \rrbracket$,
$t \le n - \mu - 1$, and $w_{\mathrm{fs}_3}(E) \le t$, we have
$$\dim_L \mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^2 + \llbracket 0, t \rrbracket) +
\dim_L \mathcal{V}_{t, E} \le n^2.$$ -/
theorem finrank_evalRothCode_add_finrank_errorPolyEval_le {n μ t : ℕ} [NeZero n]
    (hμ : μ + 1 < n) (ht : t ≤ n - μ - 1)
    (α : Module.Basis (Fin n) F L) {E : Matrix (Fin n) (Fin n) L}
    (hwt : fibreWeight3 F E ≤ t) :
    Module.finrank L (evalRothCode α (diagSetAddFin n (finIic (n := n) μ ×ˢ finIic (n := n) μ) t)) +
      Module.finrank L (errorPolyEvalSubmodule F t E) ≤ n ^ 2 := by
  set S : Finset (Fin n × Fin n) := finIic (n := n) μ ×ˢ finIic (n := n) μ
  have hbound : ∀ s ∈ S, s.1.1 + t < n ∧ s.2.1 + t < n := fun s hs ↦ by
    simp only [S, Finset.mem_product, mem_finIic] at hs
    omega
  have hdim_code :
      Module.finrank L (evalRothCode α (diagSetAddFin n S t)) =
        (μ + 1) ^ 2 + (2 * μ + 1) * t := by
    rw [finrank_evalRothCode, card_diagSetAddFin_eq hbound, embedNat_finIic_prod (by omega),
      card_sq_diagSetAdd]
  let evE : (Fin (t + 1) → L) →ₗ[L] Matrix (Fin n) (Fin n) L :=
    { toFun := fun v ↦ Matrix.of fun i₁ i₂ ↦
        ∑ ℓ : Fin (t + 1), v ℓ * (E i₁ i₂) ^ (Fintype.card F ^ ℓ.1)
      map_add' := fun u v ↦ by
        ext i₁ i₂
        simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext i₁ i₂
        simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Matrix.smul_apply, Finset.mul_sum, mul_assoc] }
  have hrange : LinearMap.range evE = errorPolyEvalSubmodule F t E := by
    ext M
    rw [LinearMap.mem_range, mem_errorPolyEvalSubmodule]
    constructor
    · rintro ⟨v, rfl⟩
      let V : LinearizedPoly L := ∑ ℓ : Fin (t + 1), Finsupp.single ℓ.1 (v ℓ)
      refine ⟨V, ?_, ?_⟩
      · intro s hs
        rw [Finset.mem_Iic]
        by_contra hnot
        apply Finsupp.mem_support_iff.mp hs
        dsimp only [V]
        rw [finsupp_sum_apply]
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        rw [Finsupp.single_apply, ite_eq_right_iff]
        intro hEq
        exact False.elim (hnot (hEq ▸ Nat.lt_succ_iff.mp ℓ.isLt))
      · ext i₁ i₂
        rw [evalLinearizedMatrix_apply, evalUniLinearMap_apply]
        have hV_sub : V.support ⊆ Finset.univ.image (Fin.val : Fin (t + 1) → ℕ) := by
          intro s hs
          by_contra hnot
          apply Finsupp.mem_support_iff.mp hs
          dsimp only [V]
          rw [finsupp_sum_apply]
          refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
          rw [Finsupp.single_apply, ite_eq_right_iff]
          intro hEq
          exact False.elim (hnot (Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, hEq⟩))
        rw [Finset.sum_subset hV_sub (fun s _ hnot ↦ by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]
        rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext hab)]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hVℓ : V ℓ.1 = v ℓ := by
          dsimp only [V]
          rw [finsupp_sum_apply, Finset.sum_eq_single ℓ]
          · simp
          · intro j _ hj
            rw [Finsupp.single_apply, ite_eq_right_iff]
            intro hEq
            exact False.elim (hj (Fin.ext hEq))
          · intro h0; exact (h0 (Finset.mem_univ ℓ)).elim
        rw [hVℓ]
    · rintro ⟨V, hV, rfl⟩
      refine ⟨fun ℓ ↦ V ℓ.1, ?_⟩
      ext i₁ i₂
      have hV_sub : V.support ⊆ Finset.univ.image (Fin.val : Fin (t + 1) → ℕ) := fun s hs ↦
        Finset.mem_image.mpr ⟨⟨s, Nat.lt_succ_of_le (Finset.mem_Iic.mp (hV hs))⟩,
          Finset.mem_univ _, rfl⟩
      calc (evE (fun ℓ ↦ V ℓ.1)) i₁ i₂
          = ∑ ℓ : Fin (t + 1), V ℓ.1 * (E i₁ i₂) ^ (Fintype.card F ^ ℓ.1) := rfl
        _ = ∑ s ∈ Finset.univ.image (Fin.val : Fin (t + 1) → ℕ),
              V s * (E i₁ i₂) ^ (Fintype.card F ^ s) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext hab)]
        _ = ∑ s ∈ V.support, V s * (E i₁ i₂) ^ (Fintype.card F ^ s) := by
            symm
            exact Finset.sum_subset hV_sub (fun s _ hnot ↦ by
              rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])
        _ = evalLinearizedMatrix F V E i₁ i₂ := by
            rw [evalLinearizedMatrix_apply, evalUniLinearMap_apply]
  have hker_pos : 1 ≤ Module.finrank L (LinearMap.ker evE) := by
    obtain ⟨V₀, hV₀_ne, hV₀_supp, _, hV₀_van⟩ :=
      exists_nonzero_annihilating_linearizedPoly (F := F) E
    let v₀ : Fin (t + 1) → L := fun ℓ ↦ V₀ ℓ.1
    have hv₀_ne : v₀ ≠ 0 := by
      rcases Finsupp.support_nonempty_iff.mpr hV₀_ne with ⟨ℓ₀, hℓ₀⟩
      have hℓ₀_le : ℓ₀ ≤ t := le_trans (Finset.mem_Iic.mp (hV₀_supp hℓ₀)) hwt
      intro h0
      have hval := congr_fun h0 ⟨ℓ₀, Nat.lt_succ_of_le hℓ₀_le⟩
      exact Finsupp.mem_support_iff.mp hℓ₀ hval
    have hv₀_ker : v₀ ∈ LinearMap.ker evE := by
      rw [LinearMap.mem_ker]
      ext i₁ i₂
      have hV₀_sub : V₀.support ⊆ Finset.univ.image (Fin.val : Fin (t + 1) → ℕ) :=
        fun s hs ↦ Finset.mem_image.mpr
          ⟨⟨s, Nat.lt_succ_of_le (le_trans (Finset.mem_Iic.mp (hV₀_supp hs)) hwt)⟩,
            Finset.mem_univ _, rfl⟩
      calc (evE v₀) i₁ i₂
          = ∑ ℓ : Fin (t + 1), V₀ ℓ.1 * (E i₁ i₂) ^ (Fintype.card F ^ ℓ.1) := rfl
        _ = ∑ s ∈ Finset.univ.image (Fin.val : Fin (t + 1) → ℕ),
              V₀ s * (E i₁ i₂) ^ (Fintype.card F ^ s) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext hab)]
        _ = ∑ s ∈ V₀.support, V₀ s * (E i₁ i₂) ^ (Fintype.card F ^ s) := by
            symm
            exact Finset.sum_subset hV₀_sub (fun s _ hnot ↦ by
              rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])
        _ = evalUniLinearMap F V₀ (E i₁ i₂) := (evalUniLinearMap_apply V₀ (E i₁ i₂)).symm
        _ = 0 := hV₀_van i₁ i₂
        _ = (0 : Matrix (Fin n) (Fin n) L) i₁ i₂ := rfl
    by_contra hlt
    have h0 : Module.finrank L (LinearMap.ker evE) = 0 := by omega
    have hbot : LinearMap.ker evE = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [hbot, Submodule.mem_bot] at hv₀_ker
    exact hv₀_ne hv₀_ker
  have hrn := LinearMap.finrank_range_add_finrank_ker evE
  rw [Module.finrank_fin_fun, hrange] at hrn
  have hdim_err : Module.finrank L (errorPolyEvalSubmodule F t E) ≤ t := by omega
  have hn_eq : n = (μ + 1) + (n - μ - 1) := by omega
  calc Module.finrank L (evalRothCode α (diagSetAddFin n S t)) +
        Module.finrank L (errorPolyEvalSubmodule F t E)
      ≤ (μ + 1) ^ 2 + (2 * μ + 1) * t + t := Nat.add_le_add hdim_code.le hdim_err
    _ = (μ + 1) ^ 2 + 2 * (μ + 1) * t := by ring
    _ ≤ (μ + 1) ^ 2 + 2 * (μ + 1) * (n - μ - 1) := by gcongr
    _ ≤ (μ + 1) ^ 2 + 2 * (μ + 1) * (n - μ - 1) + (n - μ - 1) ^ 2 := Nat.le_add_right _ _
    _ = ((μ + 1) + (n - μ - 1)) ^ 2 := by ring
    _ = n ^ 2 := by rw [← hn_eq]

end FurtherComments

end Papers.arxiv_2604_16105
