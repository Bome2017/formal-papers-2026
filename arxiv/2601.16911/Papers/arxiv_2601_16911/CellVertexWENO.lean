module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Vedral, Dmitri Kuzmin, "Cell-vertex
   WENO schemes with shock-capturing quadrature for high-order finite element discretizations of
   hyperbolic problems", arXiv:2601.16911, https://arxiv.org/abs/2601.16911. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.TENO
public import Papers.arxiv_2601_16911.Foundations

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell-Vertex WENO Reconstruction

Formalization in Lean with standard Lean axioms of Section 3 (`\label{sec:cell-vertex}`,
lines 226–357) of Joshua Vedral and Dmitri Kuzmin, *Cell-vertex WENO schemes with shock-capturing
quadrature for high-order finite element discretizations of hyperbolic problems*
(`arXiv:2601.16911v1`):

1. **Cell-cell HWENO candidate polynomials** (Section 3.1, Eqs. (20)–(21)): `hwenoCellCand`
   with exact cell-average preservation, exact multi-index derivative matching for
   $1 \le |\mathbf{k}| \le p_r$, polynomial closure in $\mathbb{P}_p(\mathbb{R}^d)$ and
   $\mathbb{Q}_p(\mathbb{R}^d)$, and self-recovery.
2. **Stage 1: Vertex-patch WENO candidate polynomials $u_{h,i}^*$** (Section 3.2,
   Eqs. (22)–(25)): `vertexPatchSmoothness`, `vertexPatchWeight`, `vertexWenoPoly`, and
   mean-corrected `vertexWenoPolyMeanCorr`, with weight positivity, simplex partition of unity,
   equal-weight recovery on constant states, shock-weight suppression ratio, exact multivariate
   Taylor-patch representations on $\mathbb{P}_p$ and $\mathbb{Q}_p$, polynomial closure, nodal
   continuity, cell-average preservation, and smoothness-sensor invariance under mean correction.
3. **Stage 2: Final cell-vertex WENO reconstruction $u_h^{e,\ast}$** (Section 3.2,
   Eqs. (26)–(28) and Remark 5): `cvWenoLinearWeight`, `cvWenoElemSmoothness`, `cvWenoWeight`,
   and `cvWenoRecon`, with linear-weight positivity for $v_e < 1000$ (including 1D intervals,
   triangles, quadrilaterals/tetrahedra, and cubes), nonlinear weight positivity and partition
   of unity, polynomial closure, exact reproduction of common polynomials and constants, smoothness
   sensor $\gamma_e = 1$ on coincident candidates, cell-average conservation with mean-corrected
   vertex candidates, and constant-shift equivariance.

## Main declarations

* Cell-cell HWENO: `Papers.arxiv_2601_16911.hwenoCellCand`,
  `Papers.arxiv_2601_16911.hwenoCellCand_cellAvg_eq`,
  `Papers.arxiv_2601_16911.multiPartial_hwenoCellCand`,
  `Papers.arxiv_2601_16911.hwenoCellCand_mem_polyFunSubmodule`,
  `Papers.arxiv_2601_16911.hwenoCellCand_mem_tensorPolyFunSubmodule`,
  `Papers.arxiv_2601_16911.hwenoCellCand_self`.
* Stage 1 vertex-patch WENO: `Papers.arxiv_2601_16911.vertexPatchSmoothness`,
  `Papers.arxiv_2601_16911.vertexPatchWeight`, `Papers.arxiv_2601_16911.vertexWenoPoly`,
  `Papers.arxiv_2601_16911.vertexWenoPolyMeanCorr`,
  `Papers.arxiv_2601_16911.vertexPatchWeight_pos`,
  `Papers.arxiv_2601_16911.sum_vertexPatchWeight_eq_one`,
  `Papers.arxiv_2601_16911.vertexPatchWeight_of_const_seminorm`,
  `Papers.arxiv_2601_16911.vertexPatchWeight_ratio`,
  `Papers.arxiv_2601_16911.vertexWenoPoly_eq_taylor_sum_poly`,
  `Papers.arxiv_2601_16911.vertexWenoPoly_eq_taylor_sum_tensor`,
  `Papers.arxiv_2601_16911.vertexWenoPoly_of_forall_eq`,
  `Papers.arxiv_2601_16911.vertexWenoPolyMeanCorr_cellAvg_eq`,
  `Papers.arxiv_2601_16911.smoothnessSensor_vertexWenoPolyMeanCorr`.
* Stage 2 cell-vertex WENO: `Papers.arxiv_2601_16911.cvWenoLinearWeight`,
  `Papers.arxiv_2601_16911.cvWenoElemSmoothness`, `Papers.arxiv_2601_16911.cvWenoWeight`,
  `Papers.arxiv_2601_16911.cvWenoRecon`,
  `Papers.arxiv_2601_16911.sum_cvWenoLinearWeight_eq_one`,
  `Papers.arxiv_2601_16911.cvWenoLinearWeight_pos`, `Papers.arxiv_2601_16911.cvWenoWeight_pos`,
  `Papers.arxiv_2601_16911.sum_cvWenoWeight_eq_one`,
  `Papers.arxiv_2601_16911.cvWenoRecon_of_forall_eq`,
  `Papers.arxiv_2601_16911.smoothnessSensor_cvWenoRecon_eq_one`,
  `Papers.arxiv_2601_16911.cvWenoRecon_cellAvg_eq`,
  `Papers.arxiv_2601_16911.cvWenoRecon_add_const`.
-/

@[expose] public section

namespace Papers.arxiv_2601_16911

open MeasureTheory

private lemma sum_ones_fin_succ_pos (m : ℕ) : (0 : ℝ) < ∑ _ : Fin (m + 1), (1 : ℝ) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_one]
  positivity

private lemma const_mem_polyFunSubmodule {d : ℕ} (p : ℕ) (c : ℝ) :
    (fun _ : ESpace d ↦ c) ∈ Module.polyFunSubmodule (ESpace d) p := by
  have h0 : (fun _ : ESpace d ↦ c) ∈ Module.polyFunSubmodule (ESpace d) 0 := by
    rw [Module.mem_polyFunSubmodule_euclidean_iff]
    refine ⟨MvPolynomial.C c, ?_, fun x ↦ by simp⟩
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_C c).trans_le (Nat.zero_le 0)
  exact Module.polyFunSubmodule_mono (Nat.zero_le p) h0

private lemma const_mem_tensorPolyFunSubmodule {d : ℕ} (p : ℕ) (c : ℝ) :
    (fun _ : ESpace d ↦ c) ∈ tensorPolyFunSubmodule d p :=
  polyFunSubmodule_le_tensorPolyFunSubmodule d p (const_mem_polyFunSubmodule p c)

private lemma integrableOn_sum_finset {ι : Type*} {d : ℕ} (s : Finset ι) {K_e : Set (ESpace d)}
    {f : ι → ESpace d → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) K_e) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) K_e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_sum_finset {ι : Type*} {d : ℕ} (s : Finset ι) {K_e : Set (ESpace d)}
    {f : ι → ESpace d → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) K_e) :
    (∫ x in K_e, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in K_e, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-! ### 1. Cell-Cell HWENO Candidate Polynomials (Section 3.1, Eqs. (20)–(21)) -/
section CellCellHWENO

variable {d : ℕ}

/-- Cell-cell Hermite WENO candidate polynomial
$u_{h,l}^e(\mathbf{x}) = u_h^{e'}(\mathbf{x}) +
\frac{1}{|K_e|} \int_{K_e} (u_h^e - u_h^{e'}) \, \mathrm{d}\mathbf{x}$
(Eq. (21) of `arXiv:2601.16911v1`). -/
noncomputable def hwenoCellCand (K_e : Set (ESpace d)) (u_e u_e' : ESpace d → ℝ)
    (x : ESpace d) : ℝ :=
  u_e' x + (∫ y in K_e, (u_e y - u_e' y)) / (volume K_e).toReal

theorem hwenoCellCand_def (K_e : Set (ESpace d)) (u_e u_e' : ESpace d → ℝ) :
    hwenoCellCand K_e u_e u_e' =
      fun x ↦ u_e' x + (∫ y in K_e, (u_e y - u_e' y)) / (volume K_e).toReal := rfl

@[simp, grind =]
theorem hwenoCellCand_apply (K_e : Set (ESpace d)) (u_e u_e' : ESpace d → ℝ) (x : ESpace d) :
    hwenoCellCand K_e u_e u_e' x =
      u_e' x + (∫ y in K_e, (u_e y - u_e' y)) / (volume K_e).toReal := rfl

/-- Self-recovery: when $u_h^{e'} = u_h^e$, the HWENO candidate polynomial equals $u_h^e$. -/
@[simp]
theorem hwenoCellCand_self (K_e : Set (ESpace d)) (u_e : ESpace d → ℝ) :
    hwenoCellCand K_e u_e u_e = u_e := by
  ext x; simp [hwenoCellCand_apply]

/-- Integral preservation on $K_e$ for `hwenoCellCand`. -/
theorem setIntegral_hwenoCellCand {K_e : Set (ESpace d)} (hK_pos : 0 < volume K_e)
    (hK_top : volume K_e ≠ ⊤) {u_e u_e' : ESpace d → ℝ}
    (hu : IntegrableOn u_e K_e) (hu' : IntegrableOn u_e' K_e) :
    ∫ x in K_e, hwenoCellCand K_e u_e u_e' x = ∫ x in K_e, u_e x := by
  set c : ℝ := (∫ y in K_e, (u_e y - u_e' y)) / (volume K_e).toReal
  have hc_int : IntegrableOn (fun _ : ESpace d ↦ c) K_e := integrableOn_const hK_top
  have hvol_ne : (volume K_e).toReal ≠ 0 := (ENNReal.toReal_pos hK_pos.ne' hK_top).ne'
  rw [hwenoCellCand_def, integral_add hu' hc_int, setIntegral_const, smul_eq_mul, Measure.real]
  dsimp only [c]
  rw [integral_sub hu hu']
  field_simp [hvol_ne]
  ring

/-- Exact cell-average preservation (Eq. (20a)):
$\frac{1}{|K_e|} \int_{K_e} u_{h,l}^e \, \mathrm{d}\mathbf{x} =
\frac{1}{|K_e|} \int_{K_e} u_h^e \, \mathrm{d}\mathbf{x}$. -/
theorem hwenoCellCand_cellAvg_eq {K_e : Set (ESpace d)} (hK_pos : 0 < volume K_e)
    (hK_top : volume K_e ≠ ⊤) {u_e u_e' : ESpace d → ℝ}
    (hu : IntegrableOn u_e K_e) (hu' : IntegrableOn u_e' K_e) :
    (∫ x in K_e, hwenoCellCand K_e u_e u_e' x) / (volume K_e).toReal =
      (∫ x in K_e, u_e x) / (volume K_e).toReal := by
  rw [setIntegral_hwenoCellCand hK_pos hK_top hu hu']

/-- Exact multi-index derivative matching (Eq. (20b)):
$D^{\mathbf{k}} u_{h,l}^e = D^{\mathbf{k}} u_h^{e'}$ for all $1 \le |\mathbf{k}| \le p_r$. -/
theorem multiPartial_hwenoCellCand (K_e : Set (ESpace d)) (u_e u_e' : ESpace d → ℝ)
    {k : Fin d → ℕ} (hk : 1 ≤ ∑ i : Fin d, k i) :
    multiPartial k (hwenoCellCand K_e u_e u_e') = multiPartial k u_e' :=
  multiPartial_add_const hk u_e' _

/-- Derivative matching for every multi-index $\mathbf{k} \in \mathrm{multiIndexSet}\,d\,p_r$. -/
theorem multiPartial_hwenoCellCand_of_mem (K_e : Set (ESpace d)) (u_e u_e' : ESpace d → ℝ)
    {p_r : ℕ} {k : Fin d → ℕ} (hk : k ∈ multiIndexSet d p_r) :
    multiPartial k (hwenoCellCand K_e u_e u_e') = multiPartial k u_e' :=
  multiPartial_hwenoCellCand K_e u_e u_e' (mem_multiIndexSet_iff.mp hk).1

/-- Scaled element seminorm invariance of `hwenoCellCand`. -/
theorem scaledElemSeminorm_hwenoCellCand (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d))
    (u_e u_e' : ESpace d → ℝ) :
    scaledElemSeminorm p h_e K_e (hwenoCellCand K_e u_e u_e') =
      scaledElemSeminorm p h_e K_e u_e' :=
  scaledElemSeminorm_add_const p h_e K_e u_e' _

/-- Polynomial closure of `hwenoCellCand` in $\mathbb{P}_p(\mathbb{R}^d)$. -/
theorem hwenoCellCand_mem_polyFunSubmodule {p : ℕ} (K_e : Set (ESpace d))
    (u_e : ESpace d → ℝ) {u_e' : ESpace d → ℝ}
    (hu' : u_e' ∈ Module.polyFunSubmodule (ESpace d) p) :
    hwenoCellCand K_e u_e u_e' ∈ Module.polyFunSubmodule (ESpace d) p :=
  Submodule.add_mem _ hu' (const_mem_polyFunSubmodule p _)

/-- Polynomial closure of `hwenoCellCand` in $\mathbb{Q}_p(\mathbb{R}^d)$. -/
theorem hwenoCellCand_mem_tensorPolyFunSubmodule {p : ℕ} (K_e : Set (ESpace d))
    (u_e : ESpace d → ℝ) {u_e' : ESpace d → ℝ}
    (hu' : u_e' ∈ tensorPolyFunSubmodule d p) :
    hwenoCellCand K_e u_e u_e' ∈ tensorPolyFunSubmodule d p :=
  Submodule.add_mem _ hu' (const_mem_tensorPolyFunSubmodule p _)

end CellCellHWENO

/-! ### 2. Stage 1: Vertex-Patch WENO Candidate Polynomials (Section 3.2, Eqs. (22)–(25)) -/
section Stage1VertexPatch

variable {d : ℕ}

/-- Pointwise vertex smoothness indicator $\beta_e^i = \|u_h^e\|_{\mathbf{x}_i}^q$
(Eq. (25) of `arXiv:2601.16911v1`). -/
noncomputable def vertexPatchSmoothness (p : ℕ) (q h_e : ℝ) (x_i : ESpace d)
    (u_e : ESpace d → ℝ) : ℝ :=
  (pointwiseSeminorm p h_e x_i u_e) ^ q

theorem vertexPatchSmoothness_def (p : ℕ) (q h_e : ℝ) (x_i : ESpace d) (u_e : ESpace d → ℝ) :
    vertexPatchSmoothness p q h_e x_i u_e = (pointwiseSeminorm p h_e x_i u_e) ^ q := rfl
theorem vertexPatchSmoothness_nonneg (p : ℕ) (q h_e : ℝ) (x_i : ESpace d) (u_e : ESpace d → ℝ) :
    0 ≤ vertexPatchSmoothness p q h_e x_i u_e :=
  Real.rpow_nonneg (pointwiseSeminorm_nonneg p h_e x_i u_e) q
theorem vertexPatchSmoothness_add_const (p : ℕ) (q h_e : ℝ) (x_i : ESpace d)
    (u_e : ESpace d → ℝ) (c : ℝ) :
    vertexPatchSmoothness p q h_e x_i (u_e + fun _ ↦ c) =
      vertexPatchSmoothness p q h_e x_i u_e := by
  rw [vertexPatchSmoothness_def, pointwiseSeminorm_add_const, ← vertexPatchSmoothness_def]
theorem vertexPatchSmoothness_const (p : ℕ) {q : ℝ} (hq : 0 < q) (h_e : ℝ) (x_i : ESpace d)
    (c : ℝ) : vertexPatchSmoothness p q h_e x_i (fun _ ↦ c) = 0 := by
  rw [vertexPatchSmoothness_def, pointwiseSeminorm_const, Real.zero_rpow hq.ne']

/-- Stage 1 nonlinear vertex-patch WENO weight $\omega_{e'}^i$ using equal linear weights
(Eq. (24) of `arXiv:2601.16911v1`) over a nonempty vertex patch indexed by `Fin (m + 1)`. -/
noncomputable def vertexPatchWeight {m : ℕ} (p r : ℕ) (q ε h_e : ℝ) (x_i : ESpace d)
    (uPatch : Fin (m + 1) → ESpace d → ℝ) (e' : Fin (m + 1)) : ℝ :=
  NumericalAnalysis.FiniteVolume.wenoJSWeight r ε (fun _ ↦ 1)
    (fun l ↦ vertexPatchSmoothness p q h_e x_i (uPatch l)) e'

theorem vertexPatchWeight_def {m : ℕ} (p r : ℕ) (q ε h_e : ℝ) (x_i : ESpace d)
    (uPatch : Fin (m + 1) → ESpace d → ℝ) (e' : Fin (m + 1)) :
    vertexPatchWeight p r q ε h_e x_i uPatch e' =
      NumericalAnalysis.FiniteVolume.wenoJSWeight r ε (fun _ ↦ 1)
        (fun l ↦ vertexPatchSmoothness p q h_e x_i (uPatch l)) e' := rfl
/-- Nonnegativity of Stage 1 vertex-patch WENO weights when `0 < ε`. -/
theorem vertexPatchWeight_nonneg {m : ℕ} (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε) (h_e : ℝ)
    (x_i : ESpace d) (uPatch : Fin (m + 1) → ESpace d → ℝ) (e' : Fin (m + 1)) :
    0 ≤ vertexPatchWeight p r q ε h_e x_i uPatch e' :=
  NumericalAnalysis.FiniteVolume.wenoJSWeight_nonneg r (fun _ ↦ zero_le_one)
    (sum_ones_fin_succ_pos m) hε (fun l ↦ vertexPatchSmoothness_nonneg p q h_e x_i (uPatch l)) e'
/-- Strict positivity of Stage 1 vertex-patch WENO weights when `0 < ε`. -/
theorem vertexPatchWeight_pos {m : ℕ} (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε) (h_e : ℝ)
    (x_i : ESpace d) (uPatch : Fin (m + 1) → ESpace d → ℝ) (e' : Fin (m + 1)) :
    0 < vertexPatchWeight p r q ε h_e x_i uPatch e' :=
  NumericalAnalysis.FiniteVolume.wenoJSWeight_pos r (fun _ ↦ zero_le_one)
    zero_lt_one hε (fun l ↦ vertexPatchSmoothness_nonneg p q h_e x_i (uPatch l))
/-- Upper bound `vertexPatchWeight ≤ 1` when `0 < ε`. -/
theorem vertexPatchWeight_le_one {m : ℕ} (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε) (h_e : ℝ)
    (x_i : ESpace d) (uPatch : Fin (m + 1) → ESpace d → ℝ) (e' : Fin (m + 1)) :
    vertexPatchWeight p r q ε h_e x_i uPatch e' ≤ 1 :=
  NumericalAnalysis.FiniteVolume.wenoJSWeight_le_one r (fun _ ↦ zero_le_one)
    (sum_ones_fin_succ_pos m) hε (fun l ↦ vertexPatchSmoothness_nonneg p q h_e x_i (uPatch l)) e'
/-- Simplex partition of unity $\sum_{e' \in \mathcal{C}(\mathbf{x}_i)} \omega_{e'}^i = 1$. -/
theorem sum_vertexPatchWeight_eq_one {m : ℕ} (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε) (h_e : ℝ)
    (x_i : ESpace d) (uPatch : Fin (m + 1) → ESpace d → ℝ) :
    ∑ e' : Fin (m + 1), vertexPatchWeight p r q ε h_e x_i uPatch e' = 1 :=
  NumericalAnalysis.FiniteVolume.sum_wenoJSWeight_eq_one r (fun _ ↦ zero_le_one)
    (sum_ones_fin_succ_pos m) hε (fun l ↦ vertexPatchSmoothness_nonneg p q h_e x_i (uPatch l))

/-- Equal-weight recovery: if all patch functions share the same vertex seminorm $s$, then
$\omega_{e'}^i = \frac{1}{m + 1}$. -/
theorem vertexPatchWeight_of_const_seminorm {m : ℕ} (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h_e : ℝ) (x_i : ESpace d) {uPatch : Fin (m + 1) → ESpace d → ℝ} {s : ℝ}
    (hs : ∀ l : Fin (m + 1), pointwiseSeminorm p h_e x_i (uPatch l) = s) (e' : Fin (m + 1)) :
    vertexPatchWeight p r q ε h_e x_i uPatch e' = 1 / ((m + 1 : ℕ) : ℝ) := by
  have hs0 : 0 ≤ s := hs 0 ▸ pointwiseSeminorm_nonneg p h_e x_i (uPatch 0)
  have hβ : ∀ l : Fin (m + 1), vertexPatchSmoothness p q h_e x_i (uPatch l) = s ^ q := fun l ↦ by
    rw [vertexPatchSmoothness_def, hs l]
  have hden_pos : 0 < (s ^ q + ε) ^ r := pow_pos (by linarith [Real.rpow_nonneg hs0 q]) r
  have hinv_ne : (1 / (s ^ q + ε) ^ r) ≠ 0 := one_div_ne_zero hden_pos.ne'
  rw [vertexPatchWeight_def, NumericalAnalysis.FiniteVolume.wenoJSWeight_def]
  simp only [NumericalAnalysis.FiniteVolume.wenoJSRawWeight_def, hβ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hinv_ne]

/-- Equal-weight recovery on piecewise constant patch states $\omega_{e'}^i = \frac{1}{m + 1}$. -/
theorem vertexPatchWeight_of_const {m : ℕ} (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε) (h_e : ℝ)
    (x_i : ESpace d) (c : Fin (m + 1) → ℝ) (e' : Fin (m + 1)) :
    vertexPatchWeight p r q ε h_e x_i (fun l _ ↦ c l) e' = 1 / ((m + 1 : ℕ) : ℝ) :=
  vertexPatchWeight_of_const_seminorm p r q hε h_e x_i
    (fun l ↦ pointwiseSeminorm_const p h_e x_i (c l)) e'

/-- Shock-weight suppression ratio
$\omega_{e'}^i / \omega_{e''}^i =
((\varepsilon + \beta_{e''}^i) / (\varepsilon + \beta_{e'}^i))^r$. -/
theorem vertexPatchWeight_ratio {m : ℕ} (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε) (h_e : ℝ)
    (x_i : ESpace d) (uPatch : Fin (m + 1) → ESpace d → ℝ) (e' e'' : Fin (m + 1)) :
    vertexPatchWeight p r q ε h_e x_i uPatch e' /
      vertexPatchWeight p r q ε h_e x_i uPatch e'' =
      ((ε + vertexPatchSmoothness p q h_e x_i (uPatch e'')) /
        (ε + vertexPatchSmoothness p q h_e x_i (uPatch e'))) ^ r := by
  have hω'' : 0 < vertexPatchWeight p r q ε h_e x_i uPatch e'' :=
    vertexPatchWeight_pos p r q hε h_e x_i uPatch e''
  have hβ' : 0 ≤ vertexPatchSmoothness p q h_e x_i (uPatch e') :=
    vertexPatchSmoothness_nonneg p q h_e x_i (uPatch e')
  have hden : (ε + vertexPatchSmoothness p q h_e x_i (uPatch e')) ^ r ≠ 0 :=
    (pow_pos (by linarith) r).ne'
  have hmul := NumericalAnalysis.FiniteVolume.wenoJSWeight_mul_pow_eq r (fun _ : Fin (m + 1) ↦ 1)
    hε (fun l ↦ vertexPatchSmoothness_nonneg p q h_e x_i (uPatch l)) e'' e'
  simp only [mul_one, ← vertexPatchWeight_def] at hmul
  rw [div_pow, div_eq_div_iff hω''.ne' hden]
  calc vertexPatchWeight p r q ε h_e x_i uPatch e' *
        (ε + vertexPatchSmoothness p q h_e x_i (uPatch e')) ^ r
    _ = vertexPatchWeight p r q ε h_e x_i uPatch e' *
          (vertexPatchSmoothness p q h_e x_i (uPatch e') + ε) ^ r := by ring
    _ = vertexPatchWeight p r q ε h_e x_i uPatch e'' *
          (vertexPatchSmoothness p q h_e x_i (uPatch e'') + ε) ^ r := hmul
    _ = (ε + vertexPatchSmoothness p q h_e x_i (uPatch e'')) ^ r *
          vertexPatchWeight p r q ε h_e x_i uPatch e'' := by ring

/-- Stage 1 vertex-patch WENO candidate polynomial
$u_{h,i}^*(\mathbf{x}) = \sum_{e' \in \mathcal{C}(\mathbf{x}_i)} \omega_{e'}^i u_h^{e'}(\mathbf{x})$
(Eq. (22) of `arXiv:2601.16911v1`). -/
noncomputable def vertexWenoPoly {m : ℕ} (p r : ℕ) (q ε h_e : ℝ) (x_i : ESpace d)
    (uPatch : Fin (m + 1) → ESpace d → ℝ) (x : ESpace d) : ℝ :=
  ∑ e' : Fin (m + 1), vertexPatchWeight p r q ε h_e x_i uPatch e' * uPatch e' x

/-- Mean-corrected vertex-patch WENO candidate polynomial
$\bar{u}_{h,i}^*(\mathbf{x}) = u_{h,i}^*(\mathbf{x}) +
\frac{1}{|K_e|} \int_{K_e} (u_h^e - u_{h,i}^*) \, \mathrm{d}\mathbf{x}$
(Eq. (23) of `arXiv:2601.16911v1`). -/
noncomputable def vertexWenoPolyMeanCorr {m : ℕ} (p r : ℕ) (q ε h_e : ℝ) (x_i : ESpace d)
    (K_e : Set (ESpace d)) (u_e : ESpace d → ℝ)
    (uPatch : Fin (m + 1) → ESpace d → ℝ) (x : ESpace d) : ℝ :=
  hwenoCellCand K_e u_e (vertexWenoPoly p r q ε h_e x_i uPatch) x

theorem vertexWenoPoly_def {m : ℕ} (p r : ℕ) (q ε h_e : ℝ) (x_i : ESpace d)
    (uPatch : Fin (m + 1) → ESpace d → ℝ) :
    vertexWenoPoly p r q ε h_e x_i uPatch =
      fun x ↦ ∑ e' : Fin (m + 1),
        vertexPatchWeight p r q ε h_e x_i uPatch e' * uPatch e' x := rfl

@[simp, grind =]
theorem vertexWenoPoly_apply {m : ℕ} (p r : ℕ) (q ε h_e : ℝ) (x_i : ESpace d)
    (uPatch : Fin (m + 1) → ESpace d → ℝ) (x : ESpace d) :
    vertexWenoPoly p r q ε h_e x_i uPatch x =
      ∑ e' : Fin (m + 1), vertexPatchWeight p r q ε h_e x_i uPatch e' * uPatch e' x := rfl

theorem vertexWenoPolyMeanCorr_def {m : ℕ} (p r : ℕ) (q ε h_e : ℝ) (x_i : ESpace d)
    (K_e : Set (ESpace d)) (u_e : ESpace d → ℝ) (uPatch : Fin (m + 1) → ESpace d → ℝ) :
    vertexWenoPolyMeanCorr p r q ε h_e x_i K_e u_e uPatch =
      fun x ↦ vertexWenoPoly p r q ε h_e x_i uPatch x +
        (∫ y in K_e, (u_e y - vertexWenoPoly p r q ε h_e x_i uPatch y)) /
          (volume K_e).toReal := rfl

@[simp, grind =]
theorem vertexWenoPolyMeanCorr_apply {m : ℕ} (p r : ℕ) (q ε h_e : ℝ) (x_i : ESpace d)
    (K_e : Set (ESpace d)) (u_e : ESpace d → ℝ) (uPatch : Fin (m + 1) → ESpace d → ℝ)
    (x : ESpace d) :
    vertexWenoPolyMeanCorr p r q ε h_e x_i K_e u_e uPatch x =
      vertexWenoPoly p r q ε h_e x_i uPatch x +
        (∫ y in K_e, (u_e y - vertexWenoPoly p r q ε h_e x_i uPatch y)) /
          (volume K_e).toReal := rfl

/-- Exact Taylor-patch representation on $\mathbb{P}_p(\mathbb{R}^d)$ (Eq. (22)):
$u_{h,i}^*(\mathbf{x}) = \sum_{0 \le |\mathbf{k}| \le p}
\frac{(\mathbf{x} - \mathbf{x}_i)^{\mathbf{k}}}{\mathbf{k}!}
\sum_{e' \in \mathcal{C}(\mathbf{x}_i)} \omega_{e'}^i \partial^{\mathbf{k}} u_h^{e'}(\mathbf{x}_i)$.
-/
theorem vertexWenoPoly_eq_taylor_sum_poly {m : ℕ} (p r : ℕ) (q ε h_e : ℝ) (x_i : ESpace d)
    {uPatch : Fin (m + 1) → ESpace d → ℝ}
    (hu : ∀ e' : Fin (m + 1), uPatch e' ∈ Module.polyFunSubmodule (ESpace d) p) (x : ESpace d) :
    vertexWenoPoly p r q ε h_e x_i uPatch x =
      ∑ k ∈ taylorIndexSet d p,
        ((∑ e' : Fin (m + 1), vertexPatchWeight p r q ε h_e x_i uPatch e' *
            multiPartial k (uPatch e') x_i) / ∏ j : Fin d, ((k j).factorial : ℝ)) *
          ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j) := by
  rw [vertexWenoPoly_apply]
  have hexp : ∀ e' : Fin (m + 1),
      vertexPatchWeight p r q ε h_e x_i uPatch e' * uPatch e' x =
        ∑ k ∈ taylorIndexSet d p,
          (vertexPatchWeight p r q ε h_e x_i uPatch e' * multiPartial k (uPatch e') x_i /
            ∏ j : Fin d, ((k j).factorial : ℝ)) *
          ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j) := fun e' ↦ by
    rw [← polyTaylorExpansion_eq_self x_i (hu e') x, polyTaylorExpansion_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_div]

/-- Exact Taylor-patch representation on $\mathbb{Q}_p(\mathbb{R}^d)$ (Eq. (22)). -/
theorem vertexWenoPoly_eq_taylor_sum_tensor {m : ℕ} (p r : ℕ) (q ε h_e : ℝ) (x_i : ESpace d)
    {uPatch : Fin (m + 1) → ESpace d → ℝ}
    (hu : ∀ e' : Fin (m + 1), uPatch e' ∈ tensorPolyFunSubmodule d p) (x : ESpace d) :
    vertexWenoPoly p r q ε h_e x_i uPatch x =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (p + 1)),
        ((∑ e' : Fin (m + 1), vertexPatchWeight p r q ε h_e x_i uPatch e' *
            multiPartial k (uPatch e') x_i) / ∏ j : Fin d, ((k j).factorial : ℝ)) *
          ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j) := by
  rw [vertexWenoPoly_apply]
  have hexp : ∀ e' : Fin (m + 1),
      vertexPatchWeight p r q ε h_e x_i uPatch e' * uPatch e' x =
        ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (p + 1)),
          (vertexPatchWeight p r q ε h_e x_i uPatch e' * multiPartial k (uPatch e') x_i /
            ∏ j : Fin d, ((k j).factorial : ℝ)) *
          ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j) := fun e' ↦ by
    rw [← tensorTaylorExpansion_eq_self x_i (hu e') x, tensorTaylorExpansion_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_div]

/-- Polynomial closure of `vertexWenoPoly` in $\mathbb{P}_p(\mathbb{R}^d)$. -/
theorem vertexWenoPoly_mem_polyFunSubmodule {m : ℕ} (p r : ℕ) (q ε h_e : ℝ) (x_i : ESpace d)
    {uPatch : Fin (m + 1) → ESpace d → ℝ}
    (hu : ∀ e' : Fin (m + 1), uPatch e' ∈ Module.polyFunSubmodule (ESpace d) p) :
    vertexWenoPoly p r q ε h_e x_i uPatch ∈ Module.polyFunSubmodule (ESpace d) p := by
  have heq : vertexWenoPoly p r q ε h_e x_i uPatch =
      ∑ e' : Fin (m + 1), vertexPatchWeight p r q ε h_e x_i uPatch e' • uPatch e' := by
    ext x; simp [vertexWenoPoly_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun e' _ ↦ Submodule.smul_mem _ _ (hu e')

/-- Polynomial closure of `vertexWenoPoly` in $\mathbb{Q}_p(\mathbb{R}^d)$. -/
theorem vertexWenoPoly_mem_tensorPolyFunSubmodule {m : ℕ} (p r : ℕ) (q ε h_e : ℝ)
    (x_i : ESpace d) {uPatch : Fin (m + 1) → ESpace d → ℝ}
    (hu : ∀ e' : Fin (m + 1), uPatch e' ∈ tensorPolyFunSubmodule d p) :
    vertexWenoPoly p r q ε h_e x_i uPatch ∈ tensorPolyFunSubmodule d p := by
  have heq : vertexWenoPoly p r q ε h_e x_i uPatch =
      ∑ e' : Fin (m + 1), vertexPatchWeight p r q ε h_e x_i uPatch e' • uPatch e' := by
    ext x; simp [vertexWenoPoly_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun e' _ ↦ Submodule.smul_mem _ _ (hu e')

/-- Polynomial closure of `vertexWenoPolyMeanCorr` in $\mathbb{P}_p(\mathbb{R}^d)$. -/
theorem vertexWenoPolyMeanCorr_mem_polyFunSubmodule {m : ℕ} (p r : ℕ) (q ε h_e : ℝ)
    (x_i : ESpace d) (K_e : Set (ESpace d)) (u_e : ESpace d → ℝ)
    {uPatch : Fin (m + 1) → ESpace d → ℝ}
    (hu : ∀ e' : Fin (m + 1), uPatch e' ∈ Module.polyFunSubmodule (ESpace d) p) :
    vertexWenoPolyMeanCorr p r q ε h_e x_i K_e u_e uPatch ∈
      Module.polyFunSubmodule (ESpace d) p :=
  hwenoCellCand_mem_polyFunSubmodule K_e u_e
    (vertexWenoPoly_mem_polyFunSubmodule p r q ε h_e x_i hu)

/-- Polynomial closure of `vertexWenoPolyMeanCorr` in $\mathbb{Q}_p(\mathbb{R}^d)$. -/
theorem vertexWenoPolyMeanCorr_mem_tensorPolyFunSubmodule {m : ℕ} (p r : ℕ) (q ε h_e : ℝ)
    (x_i : ESpace d) (K_e : Set (ESpace d)) (u_e : ESpace d → ℝ)
    {uPatch : Fin (m + 1) → ESpace d → ℝ}
    (hu : ∀ e' : Fin (m + 1), uPatch e' ∈ tensorPolyFunSubmodule d p) :
    vertexWenoPolyMeanCorr p r q ε h_e x_i K_e u_e uPatch ∈ tensorPolyFunSubmodule d p :=
  hwenoCellCand_mem_tensorPolyFunSubmodule K_e u_e
    (vertexWenoPoly_mem_tensorPolyFunSubmodule p r q ε h_e x_i hu)

/-- Exact reproduction of any common function/polynomial $w$ across the vertex patch. -/
theorem vertexWenoPoly_of_forall_eq {m : ℕ} (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε) (h_e : ℝ)
    (x_i : ESpace d) {uPatch : Fin (m + 1) → ESpace d → ℝ} {w : ESpace d → ℝ}
    (hw : ∀ e' : Fin (m + 1), uPatch e' = w) :
    vertexWenoPoly p r q ε h_e x_i uPatch = w := by
  ext x
  rw [vertexWenoPoly_apply]
  simp_rw [hw, ← Finset.sum_mul, sum_vertexPatchWeight_eq_one p r q hε h_e x_i uPatch, one_mul]

/-- Nodal continuity at $\mathbf{x}_i$: if every patch function evaluates to $c$ at
$\mathbf{x}_i$, then $u_{h,i}^*(\mathbf{x}_i) = c$. -/
theorem vertexWenoPoly_apply_of_forall_apply_eq {m : ℕ} (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h_e : ℝ) (x_i : ESpace d) {uPatch : Fin (m + 1) → ESpace d → ℝ} {c : ℝ}
    (hc : ∀ e' : Fin (m + 1), uPatch e' x_i = c) :
    vertexWenoPoly p r q ε h_e x_i uPatch x_i = c := by
  rw [vertexWenoPoly_apply]
  simp_rw [hc, ← Finset.sum_mul, sum_vertexPatchWeight_eq_one p r q hε h_e x_i uPatch, one_mul]

/-- Constant-shift equivariance of `vertexWenoPoly`. -/
theorem vertexWenoPoly_add_const {m : ℕ} (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε) (h_e : ℝ)
    (x_i : ESpace d) (uPatch : Fin (m + 1) → ESpace d → ℝ) (c : ℝ) :
    vertexWenoPoly p r q ε h_e x_i (fun e' ↦ uPatch e' + fun _ ↦ c) =
      vertexWenoPoly p r q ε h_e x_i uPatch + fun _ ↦ c := by
  have hw : ∀ e' : Fin (m + 1),
      vertexPatchWeight p r q ε h_e x_i (fun l ↦ uPatch l + fun _ ↦ c) e' =
        vertexPatchWeight p r q ε h_e x_i uPatch e' := fun e' ↦ by
    simp only [vertexPatchWeight_def, vertexPatchSmoothness_add_const]
  ext x
  simp only [vertexWenoPoly_apply, hw, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_vertexPatchWeight_eq_one p r q hε h_e x_i uPatch, one_mul]

/-- Cell-average preservation of `vertexWenoPolyMeanCorr` on $K_e$. -/
theorem vertexWenoPolyMeanCorr_cellAvg_eq {m : ℕ} (p r : ℕ) (q ε h_e : ℝ) (x_i : ESpace d)
    {K_e : Set (ESpace d)} (hK_pos : 0 < volume K_e) (hK_top : volume K_e ≠ ⊤)
    {u_e : ESpace d → ℝ} (hu : IntegrableOn u_e K_e)
    {uPatch : Fin (m + 1) → ESpace d → ℝ}
    (hPatch : ∀ e' : Fin (m + 1), IntegrableOn (uPatch e') K_e) :
    (∫ x in K_e, vertexWenoPolyMeanCorr p r q ε h_e x_i K_e u_e uPatch x) /
        (volume K_e).toReal =
      (∫ x in K_e, u_e x) / (volume K_e).toReal := by
  have hw_int : IntegrableOn (vertexWenoPoly p r q ε h_e x_i uPatch) K_e :=
    integrableOn_sum_finset Finset.univ fun e' _ ↦ (hPatch e').const_mul _
  exact hwenoCellCand_cellAvg_eq hK_pos hK_top hu hw_int

/-- Smoothness sensor invariance under mean correction of the vertex candidate polynomial. -/
theorem smoothnessSensor_vertexWenoPolyMeanCorr {m : ℕ} (p_s : ℕ) (q_s h_s : ℝ)
    (p r : ℕ) (q ε h_e : ℝ) (x_i : ESpace d) (K_e : Set (ESpace d)) (u_e : ESpace d → ℝ)
    (uPatch : Fin (m + 1) → ESpace d → ℝ) :
    smoothnessSensor p_s q_s h_s K_e u_e
        (vertexWenoPolyMeanCorr p r q ε h_e x_i K_e u_e uPatch) =
      smoothnessSensor p_s q_s h_s K_e u_e (vertexWenoPoly p r q ε h_e x_i uPatch) :=
  smoothnessSensor_add_const_right p_s q_s h_s K_e u_e
    (vertexWenoPoly p r q ε h_e x_i uPatch) _

end Stage1VertexPatch

/-! ### 3. Stage 2: Final Cell-Vertex WENO Reconstruction (Section 3.2, Eqs. (26)–(28)) -/
section Stage2CellVertex

variable {d : ℕ}

/-- Linear weights $\gamma_l^e$ for Stage 2 cell-vertex WENO reconstruction (Section 3.2,
line 348 of `arXiv:2601.16911v1`): $\gamma_0^e = 1 - v_e \cdot 10^{-3}$ for the cell polynomial
$u_{h,0}^e = u_h^e$ and $\gamma_l^e = 10^{-3}$ for each of the $v_e$ vertex candidates. -/
noncomputable def cvWenoLinearWeight (v_e : ℕ) (l : Fin (v_e + 1)) : ℝ :=
  if l = 0 then 1 - (v_e : ℝ) * (1 / 1000) else 1 / 1000

@[simp] theorem cvWenoLinearWeight_zero (v_e : ℕ) :
    cvWenoLinearWeight v_e 0 = 1 - (v_e : ℝ) * (1 / 1000) := rfl
@[simp] theorem cvWenoLinearWeight_succ (v_e : ℕ) (j : Fin v_e) :
    cvWenoLinearWeight v_e j.succ = 1 / 1000 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero j)
/-- The Stage 2 linear weights sum to $1$: $\sum_{l=0}^{v_e} \gamma_l^e = 1$. -/
theorem sum_cvWenoLinearWeight_eq_one (v_e : ℕ) :
    ∑ l : Fin (v_e + 1), cvWenoLinearWeight v_e l = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [cvWenoLinearWeight_zero, cvWenoLinearWeight_succ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
/-- Strict positivity of every Stage 2 linear weight whenever $v_e < 1000$. -/
theorem cvWenoLinearWeight_pos {v_e : ℕ} (hv : v_e < 1000) (l : Fin (v_e + 1)) :
    0 < cvWenoLinearWeight v_e l := by
  refine Fin.cases ?_ (fun j ↦ ?_) l
  · rw [cvWenoLinearWeight_zero]
    have hv' : (v_e : ℝ) < 1000 := Nat.cast_lt.mpr hv
    linarith
  · rw [cvWenoLinearWeight_succ]
    norm_num
/-- Positivity of Stage 2 linear weights for 1D intervals ($v_e = 2$, Remark 5). -/
theorem cvWenoLinearWeight_pos_interval (l : Fin 3) : 0 < cvWenoLinearWeight 2 l :=
  cvWenoLinearWeight_pos (by omega) l
/-- Positivity of Stage 2 linear weights for triangles ($v_e = 3$, Remark 5). -/
theorem cvWenoLinearWeight_pos_triangle (l : Fin 4) : 0 < cvWenoLinearWeight 3 l :=
  cvWenoLinearWeight_pos (by omega) l
/-- Positivity of Stage 2 linear weights for quadrilaterals and tetrahedra ($v_e = 4$, Remark 5). -/
theorem cvWenoLinearWeight_pos_quad_tet (l : Fin 5) : 0 < cvWenoLinearWeight 4 l :=
  cvWenoLinearWeight_pos (by omega) l
/-- Positivity of Stage 2 linear weights for cubes ($v_e = 8$, Remark 5). -/
theorem cvWenoLinearWeight_pos_cube (l : Fin 9) : 0 < cvWenoLinearWeight 8 l :=
  cvWenoLinearWeight_pos (by omega) l

/-- Element-level smoothness indicator $\beta_l^e = \|u_{h,l}^e\|_e^q$
(Eq. (28) of `arXiv:2601.16911v1`). -/
noncomputable def cvWenoElemSmoothness (p : ℕ) (q h_e : ℝ) (K_e : Set (ESpace d))
    (u_l : ESpace d → ℝ) : ℝ :=
  (scaledElemSeminorm p h_e K_e u_l) ^ q

theorem cvWenoElemSmoothness_def (p : ℕ) (q h_e : ℝ) (K_e : Set (ESpace d))
    (u_l : ESpace d → ℝ) :
    cvWenoElemSmoothness p q h_e K_e u_l = (scaledElemSeminorm p h_e K_e u_l) ^ q := rfl
theorem cvWenoElemSmoothness_nonneg (p : ℕ) (q h_e : ℝ) (K_e : Set (ESpace d))
    (u_l : ESpace d → ℝ) :
    0 ≤ cvWenoElemSmoothness p q h_e K_e u_l :=
  Real.rpow_nonneg (scaledElemSeminorm_nonneg p h_e K_e u_l) q
theorem cvWenoElemSmoothness_add_const (p : ℕ) (q h_e : ℝ) (K_e : Set (ESpace d))
    (u_l : ESpace d → ℝ) (c : ℝ) :
    cvWenoElemSmoothness p q h_e K_e (u_l + fun _ ↦ c) =
      cvWenoElemSmoothness p q h_e K_e u_l := by
  rw [cvWenoElemSmoothness_def, scaledElemSeminorm_add_const, ← cvWenoElemSmoothness_def]

/-- Stage 2 nonlinear cell-vertex WENO weight $\omega_l^e$
(Eq. (27) of `arXiv:2601.16911v1`). -/
noncomputable def cvWenoWeight {v_e : ℕ} (p r : ℕ) (q ε h_e : ℝ) (K_e : Set (ESpace d))
    (uCand : Fin (v_e + 1) → ESpace d → ℝ) (l : Fin (v_e + 1)) : ℝ :=
  NumericalAnalysis.FiniteVolume.wenoJSWeight r ε (cvWenoLinearWeight v_e)
    (fun j ↦ cvWenoElemSmoothness p q h_e K_e (uCand j)) l

theorem cvWenoWeight_def {v_e : ℕ} (p r : ℕ) (q ε h_e : ℝ) (K_e : Set (ESpace d))
    (uCand : Fin (v_e + 1) → ESpace d → ℝ) (l : Fin (v_e + 1)) :
    cvWenoWeight p r q ε h_e K_e uCand l =
      NumericalAnalysis.FiniteVolume.wenoJSWeight r ε (cvWenoLinearWeight v_e)
        (fun j ↦ cvWenoElemSmoothness p q h_e K_e (uCand j)) l := rfl
/-- Nonnegativity of Stage 2 nonlinear weights for $v_e < 1000$ and $0 < \varepsilon$. -/
theorem cvWenoWeight_nonneg {v_e : ℕ} (hv : v_e < 1000) (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h_e : ℝ) (K_e : Set (ESpace d)) (uCand : Fin (v_e + 1) → ESpace d → ℝ)
    (l : Fin (v_e + 1)) :
    0 ≤ cvWenoWeight p r q ε h_e K_e uCand l :=
  NumericalAnalysis.FiniteVolume.wenoJSWeight_nonneg r
    (fun j ↦ (cvWenoLinearWeight_pos hv j).le)
    (by rw [sum_cvWenoLinearWeight_eq_one]; exact zero_lt_one)
    hε (fun j ↦ cvWenoElemSmoothness_nonneg p q h_e K_e (uCand j)) l
/-- Strict positivity of Stage 2 nonlinear weights for $v_e < 1000$ and $0 < \varepsilon$. -/
theorem cvWenoWeight_pos {v_e : ℕ} (hv : v_e < 1000) (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h_e : ℝ) (K_e : Set (ESpace d)) (uCand : Fin (v_e + 1) → ESpace d → ℝ)
    (l : Fin (v_e + 1)) :
    0 < cvWenoWeight p r q ε h_e K_e uCand l :=
  NumericalAnalysis.FiniteVolume.wenoJSWeight_pos r
    (fun j ↦ (cvWenoLinearWeight_pos hv j).le)
    (cvWenoLinearWeight_pos hv l) hε
    (fun j ↦ cvWenoElemSmoothness_nonneg p q h_e K_e (uCand j))
/-- Upper bound `cvWenoWeight ≤ 1` for $v_e < 1000$ and $0 < \varepsilon$. -/
theorem cvWenoWeight_le_one {v_e : ℕ} (hv : v_e < 1000) (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h_e : ℝ) (K_e : Set (ESpace d)) (uCand : Fin (v_e + 1) → ESpace d → ℝ)
    (l : Fin (v_e + 1)) :
    cvWenoWeight p r q ε h_e K_e uCand l ≤ 1 :=
  NumericalAnalysis.FiniteVolume.wenoJSWeight_le_one r
    (fun j ↦ (cvWenoLinearWeight_pos hv j).le)
    (by rw [sum_cvWenoLinearWeight_eq_one]; exact zero_lt_one)
    hε (fun j ↦ cvWenoElemSmoothness_nonneg p q h_e K_e (uCand j)) l
/-- Partition of unity $\sum_{l=0}^{v_e} \omega_l^e = 1$ for Stage 2 nonlinear weights. -/
theorem sum_cvWenoWeight_eq_one {v_e : ℕ} (hv : v_e < 1000) (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h_e : ℝ) (K_e : Set (ESpace d)) (uCand : Fin (v_e + 1) → ESpace d → ℝ) :
    ∑ l : Fin (v_e + 1), cvWenoWeight p r q ε h_e K_e uCand l = 1 :=
  NumericalAnalysis.FiniteVolume.sum_wenoJSWeight_eq_one r
    (fun j ↦ (cvWenoLinearWeight_pos hv j).le)
    (by rw [sum_cvWenoLinearWeight_eq_one]; exact zero_lt_one)
    hε (fun j ↦ cvWenoElemSmoothness_nonneg p q h_e K_e (uCand j))

/-- Reduction of Stage 2 nonlinear weights to linear weights $\omega_l^e = \gamma_l^e$ whenever all
candidate polynomials share the same scaled element seminorm $s$. -/
theorem cvWenoWeight_of_const_seminorm {v_e : ℕ} (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h_e : ℝ) (K_e : Set (ESpace d)) {uCand : Fin (v_e + 1) → ESpace d → ℝ} {s : ℝ}
    (hs : ∀ j : Fin (v_e + 1), scaledElemSeminorm p h_e K_e (uCand j) = s)
    (l : Fin (v_e + 1)) :
    cvWenoWeight p r q ε h_e K_e uCand l = cvWenoLinearWeight v_e l := by
  have hs0 : 0 ≤ s := hs 0 ▸ scaledElemSeminorm_nonneg p h_e K_e (uCand 0)
  have hβ : ∀ j : Fin (v_e + 1), cvWenoElemSmoothness p q h_e K_e (uCand j) = s ^ q := fun j ↦ by
    rw [cvWenoElemSmoothness_def, hs j]
  have hden_pos : 0 < (s ^ q + ε) ^ r := pow_pos (by linarith [Real.rpow_nonneg hs0 q]) r
  have hinv_ne : (1 / (s ^ q + ε) ^ r) ≠ 0 := one_div_ne_zero hden_pos.ne'
  rw [cvWenoWeight_def, NumericalAnalysis.FiniteVolume.wenoJSWeight_def]
  simp only [NumericalAnalysis.FiniteVolume.wenoJSRawWeight_def, hβ, div_eq_mul_inv,
    ← Finset.sum_mul, sum_cvWenoLinearWeight_eq_one, one_mul]
  field_simp [hinv_ne]

/-- Final cell-vertex WENO reconstruction
$u_h^{e,\ast}(\mathbf{x}) = \sum_{l=0}^{v_e} \omega_l^e u_{h,l}^e(\mathbf{x})$
(Eq. (26) of `arXiv:2601.16911v1`), where `uCand 0` is $u_{h,0}^e = u_h^e$ and `uCand j.succ`
are the $v_e$ vertex candidates. -/
noncomputable def cvWenoRecon {v_e : ℕ} (p r : ℕ) (q ε h_e : ℝ) (K_e : Set (ESpace d))
    (uCand : Fin (v_e + 1) → ESpace d → ℝ) (x : ESpace d) : ℝ :=
  ∑ l : Fin (v_e + 1), cvWenoWeight p r q ε h_e K_e uCand l * uCand l x

theorem cvWenoRecon_def {v_e : ℕ} (p r : ℕ) (q ε h_e : ℝ) (K_e : Set (ESpace d))
    (uCand : Fin (v_e + 1) → ESpace d → ℝ) :
    cvWenoRecon p r q ε h_e K_e uCand =
      fun x ↦ ∑ l : Fin (v_e + 1), cvWenoWeight p r q ε h_e K_e uCand l * uCand l x := rfl

@[simp, grind =]
theorem cvWenoRecon_apply {v_e : ℕ} (p r : ℕ) (q ε h_e : ℝ) (K_e : Set (ESpace d))
    (uCand : Fin (v_e + 1) → ESpace d → ℝ) (x : ESpace d) :
    cvWenoRecon p r q ε h_e K_e uCand x =
      ∑ l : Fin (v_e + 1), cvWenoWeight p r q ε h_e K_e uCand l * uCand l x := rfl

/-- Polynomial closure $u_h^{e,\ast} \in \mathbb{P}_p(\mathbb{R}^d)$ (Eq. (26)). -/
theorem cvWenoRecon_mem_polyFunSubmodule {v_e : ℕ} (p r : ℕ) (q ε h_e : ℝ)
    (K_e : Set (ESpace d)) {uCand : Fin (v_e + 1) → ESpace d → ℝ}
    (hu : ∀ l : Fin (v_e + 1), uCand l ∈ Module.polyFunSubmodule (ESpace d) p) :
    cvWenoRecon p r q ε h_e K_e uCand ∈ Module.polyFunSubmodule (ESpace d) p := by
  have heq : cvWenoRecon p r q ε h_e K_e uCand =
      ∑ l : Fin (v_e + 1), cvWenoWeight p r q ε h_e K_e uCand l • uCand l := by
    ext x; simp [cvWenoRecon_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (hu l)

/-- Polynomial closure $u_h^{e,\ast} \in \mathbb{Q}_p(\mathbb{R}^d)$ for tensor-product
elements. -/
theorem cvWenoRecon_mem_tensorPolyFunSubmodule {v_e : ℕ} (p r : ℕ) (q ε h_e : ℝ)
    (K_e : Set (ESpace d)) {uCand : Fin (v_e + 1) → ESpace d → ℝ}
    (hu : ∀ l : Fin (v_e + 1), uCand l ∈ tensorPolyFunSubmodule d p) :
    cvWenoRecon p r q ε h_e K_e uCand ∈ tensorPolyFunSubmodule d p := by
  have heq : cvWenoRecon p r q ε h_e K_e uCand =
      ∑ l : Fin (v_e + 1), cvWenoWeight p r q ε h_e K_e uCand l • uCand l := by
    ext x; simp [cvWenoRecon_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (hu l)

/-- Exact reproduction of any common function/polynomial $w$ across the cell and all vertex
patches. -/
theorem cvWenoRecon_of_forall_eq {v_e : ℕ} (hv : v_e < 1000) (p r : ℕ) (q : ℝ) {ε : ℝ}
    (hε : 0 < ε) (h_e : ℝ) (K_e : Set (ESpace d)) {uCand : Fin (v_e + 1) → ESpace d → ℝ}
    {w : ESpace d → ℝ} (hw : ∀ l : Fin (v_e + 1), uCand l = w) :
    cvWenoRecon p r q ε h_e K_e uCand = w := by
  ext x
  rw [cvWenoRecon_apply]
  simp_rw [hw, ← Finset.sum_mul, sum_cvWenoWeight_eq_one hv p r q hε h_e K_e uCand, one_mul]

/-- Exact reproduction of constants by `cvWenoRecon`. -/
theorem cvWenoRecon_const {v_e : ℕ} (hv : v_e < 1000) (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h_e : ℝ) (K_e : Set (ESpace d)) (c : ℝ) :
    cvWenoRecon p r q ε h_e K_e (fun (_ : Fin (v_e + 1)) (_ : ESpace d) ↦ c) = fun _ ↦ c :=
  cvWenoRecon_of_forall_eq hv p r q hε h_e K_e fun _ ↦ rfl

/-- Constant-shift equivariance of `cvWenoRecon`: shifting all candidate polynomials by a constant
$c$ shifts the reconstruction $u_h^{e,\ast}$ by $c$. -/
theorem cvWenoRecon_add_const {v_e : ℕ} (hv : v_e < 1000) (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h_e : ℝ) (K_e : Set (ESpace d)) (uCand : Fin (v_e + 1) → ESpace d → ℝ) (c : ℝ) :
    cvWenoRecon p r q ε h_e K_e (fun l ↦ uCand l + fun _ ↦ c) =
      cvWenoRecon p r q ε h_e K_e uCand + fun _ ↦ c := by
  have hw : ∀ l : Fin (v_e + 1),
      cvWenoWeight p r q ε h_e K_e (fun j ↦ uCand j + fun _ ↦ c) l =
        cvWenoWeight p r q ε h_e K_e uCand l := fun l ↦ by
    simp only [cvWenoWeight_def, cvWenoElemSmoothness_add_const]
  ext x
  simp only [cvWenoRecon_apply, hw, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_cvWenoWeight_eq_one hv p r q hε h_e K_e uCand, one_mul]

/-- Smoothness sensor unity $\gamma_e(u_h^e, u_h^{e,\ast}) = 1$ when all candidate polynomials
coincide with the cell polynomial $u_h^e = u_{h,0}^e$. -/
theorem smoothnessSensor_cvWenoRecon_eq_one {v_e : ℕ} (hv : v_e < 1000) (p_s : ℕ) {q_s : ℝ}
    (hq_s : 0 < q_s) (h_s : ℝ) (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε) (h_e : ℝ)
    (K_e : Set (ESpace d)) {uCand : Fin (v_e + 1) → ESpace d → ℝ}
    (hcoinc : ∀ l : Fin (v_e + 1), uCand l = uCand 0) :
    smoothnessSensor p_s q_s h_s K_e (uCand 0) (cvWenoRecon p r q ε h_e K_e uCand) = 1 := by
  rw [cvWenoRecon_of_forall_eq hv p r q hε h_e K_e hcoinc]
  exact smoothnessSensor_self p_s hq_s h_s K_e (uCand 0)

/-- Smoothness sensor unity $\gamma_e(u_h^e, u_h^{e,\ast}) = 1$ even when candidate polynomials
differ from $u_{h,0}^e$ by constant cell-average corrections $c_l$. -/
theorem smoothnessSensor_cvWenoRecon_eq_one_of_add_const {v_e : ℕ} (hv : v_e < 1000) (p_s : ℕ)
    {q_s : ℝ} (hq_s : 0 < q_s) (h_s : ℝ) (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε) (h_e : ℝ)
    (K_e : Set (ESpace d)) {uCand : Fin (v_e + 1) → ESpace d → ℝ} {c : Fin (v_e + 1) → ℝ}
    (hshift : ∀ l : Fin (v_e + 1), uCand l = uCand 0 + fun _ ↦ c l) :
    smoothnessSensor p_s q_s h_s K_e (uCand 0) (cvWenoRecon p r q ε h_e K_e uCand) = 1 := by
  have hrecon : cvWenoRecon p r q ε h_e K_e uCand =
      uCand 0 + fun _ ↦ ∑ l : Fin (v_e + 1), cvWenoWeight p r q ε h_e K_e uCand l * c l := by
    ext x
    rw [cvWenoRecon_apply, Finset.sum_congr rfl fun l _ ↦ by rw [hshift l]]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_cvWenoWeight_eq_one hv p r q hε h_e K_e uCand, one_mul]
  rw [hrecon, smoothnessSensor_add_const_right, smoothnessSensor_self p_s hq_s h_s K_e (uCand 0)]

/-- Cell-average conservation for Stage 2 cell-vertex WENO reconstruction whenever all candidates
share the cell average of $u_{h,0}^e$ on $K_e$. -/
theorem cvWenoRecon_cellAvg_eq {v_e : ℕ} (hv : v_e < 1000) (p r : ℕ) (q : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h_e : ℝ) {K_e : Set (ESpace d)} (hK_pos : 0 < volume K_e) (hK_top : volume K_e ≠ ⊤)
    {uCand : Fin (v_e + 1) → ESpace d → ℝ}
    (hint : ∀ l : Fin (v_e + 1), IntegrableOn (uCand l) K_e)
    (havg : ∀ l : Fin (v_e + 1),
      (∫ x in K_e, uCand l x) / (volume K_e).toReal =
        (∫ x in K_e, uCand 0 x) / (volume K_e).toReal) :
    (∫ x in K_e, cvWenoRecon p r q ε h_e K_e uCand x) / (volume K_e).toReal =
      (∫ x in K_e, uCand 0 x) / (volume K_e).toReal := by
  have hvol_ne : (volume K_e).toReal ≠ 0 := (ENNReal.toReal_pos hK_pos.ne' hK_top).ne'
  have hint_sum : (∫ x in K_e, ∑ l : Fin (v_e + 1),
      cvWenoWeight p r q ε h_e K_e uCand l * uCand l x) =
      ∑ l : Fin (v_e + 1),
        cvWenoWeight p r q ε h_e K_e uCand l * ∫ x in K_e, uCand l x := by
    rw [setIntegral_sum_finset Finset.univ fun l _ ↦ (hint l).const_mul _]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  have hint_eq : ∀ l : Fin (v_e + 1), ∫ x in K_e, uCand l x = ∫ x in K_e, uCand 0 x :=
    fun l ↦ mul_right_cancel₀ hvol_ne ((div_eq_div_iff hvol_ne hvol_ne).mp (havg l))
  rw [cvWenoRecon_def, hint_sum]
  simp_rw [hint_eq, ← Finset.sum_mul, sum_cvWenoWeight_eq_one hv p r q hε h_e K_e uCand, one_mul]

/-- End-to-end two-stage cell-average conservation when $u_{h,0}^e = u_h^e$ and each vertex
candidate is mean-corrected via `vertexWenoPolyMeanCorr`. -/
theorem cvWenoRecon_meanCorr_cellAvg_eq {v_e m : ℕ} (hv : v_e < 1000) (p r : ℕ) (q : ℝ)
    {ε : ℝ} (hε : 0 < ε) (h_e : ℝ) (x_vert : Fin v_e → ESpace d)
    {K_e : Set (ESpace d)} (hK_pos : 0 < volume K_e) (hK_top : volume K_e ≠ ⊤)
    {u_e : ESpace d → ℝ} (hu : IntegrableOn u_e K_e)
    {uPatch : Fin v_e → Fin (m + 1) → ESpace d → ℝ}
    (hPatch : ∀ (j : Fin v_e) (e' : Fin (m + 1)), IntegrableOn (uPatch j e') K_e) :
    (∫ x in K_e, cvWenoRecon p r q ε h_e K_e
        (Fin.cons u_e fun j ↦ vertexWenoPolyMeanCorr p r q ε h_e (x_vert j) K_e u_e (uPatch j))
        x) / (volume K_e).toReal =
      (∫ x in K_e, u_e x) / (volume K_e).toReal := by
  let uCand : Fin (v_e + 1) → ESpace d → ℝ :=
    Fin.cons u_e fun j ↦ vertexWenoPolyMeanCorr p r q ε h_e (x_vert j) K_e u_e (uPatch j)
  have hint : ∀ l : Fin (v_e + 1), IntegrableOn (uCand l) K_e := by
    refine Fin.cases hu (fun j ↦ ?_)
    have hw_int : IntegrableOn (vertexWenoPoly p r q ε h_e (x_vert j) (uPatch j)) K_e :=
      integrableOn_sum_finset Finset.univ fun e' _ ↦ (hPatch j e').const_mul _
    exact hw_int.add (integrableOn_const hK_top)
  have havg : ∀ l : Fin (v_e + 1),
      (∫ x in K_e, uCand l x) / (volume K_e).toReal =
        (∫ x in K_e, uCand 0 x) / (volume K_e).toReal := by
    refine Fin.cases rfl (fun j ↦ ?_)
    exact vertexWenoPolyMeanCorr_cellAvg_eq p r q ε h_e (x_vert j) hK_pos hK_top hu (hPatch j)
  exact cvWenoRecon_cellAvg_eq hv p r q hε h_e hK_pos hK_top hint havg
end Stage2CellVertex
end Papers.arxiv_2601_16911
