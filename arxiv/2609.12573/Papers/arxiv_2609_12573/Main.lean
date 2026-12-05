module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Haoran Zhu, "Quantum entropy
   and the Bannai--Ito multiplicity conjecture", arXiv:2609.12573,
   https://arxiv.org/abs/2609.12573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import Papers.arxiv_2609_12573.PartialTrace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Entropy Inequalities and the Bannai--Ito and Stanton Multiplicity Conjectures

This module completes the formalization of Gary Greaves and Haoran Zhu, *"Quantum entropy and the
Bannai--Ito multiplicity conjecture"*, `arXiv:2609.12573`, proving Section 3.3 (`Density matrices
and entropy`) and all main results in Section 1 (`Introduction`):

1. **Normalized projection density states and subspace entropy**:
   `normalizedProjMatrix E t` ($m_t^{-1} \mathsf{P}_t$), its density-matrix property
   `isDensityMatrix_normalizedProjMatrix`, von Neumann entropy
   `vonNeumannEntropy_normalizedProjMatrix` ($h(m_t^{-1} \mathsf{P}_t) = \log m_t$), and partial
   trace telescoping `partialTraceTail_normalizedProjMatrix`
   ($\mathrm{Tr}_{t - r}(m_t^{-1} \mathsf{P}_t) = m_r^{-1} \mathsf{P}_r$).
2. **Tripartite block marginals and $S_J = \log m_j$** (lines 598–651):
   tripartite block splitting $\mathfrak{X}_1 \times \mathfrak{X}_2 \times \mathfrak{X}_3 =
   \mathfrak{X}^a \times \mathfrak{X}^b \times \mathfrak{X}^c \simeq \mathfrak{X}^{a + b + c}$,
   subset entropy `blockSubsetEntropy E a b c J` ($S_J := h(\mathrm{Tr}_{\overline{J}}(m_t^{-1}
   \mathsf{P}_t))$) with `blockSubsetEntropy_eq_log_multiplicity` ($S_J = \log m_j$ for every
   $J \subseteq \{1, 2, 3\}$), and Lieb–Ruskai strong subadditivity
   (`\label{eq:strong-subadditivity}`) and weak monotonicity (`\label{eq:weak-monotonicity}`) on
   `tripartiteProjDensity E a b c`.
3. **Theorem 1.1 (`\label{thm:main}`)**: for any symmetric $d$-class association scheme with
   $Q$-polynomial primitive idempotent ordering $E_0, \dots, E_d$ and all $a, b, c \in \mathbb{N}$
   with $a + b + c \le d$,
   `m_{a+b} m_{b+c} ≥ m_b m_{a+b+c}` (`\label{eq:intro-ssa}`) and
   `m_{a+b} m_{a+c} ≥ m_b m_c` (`\label{eq:intro-wm}`), stated both for
   `AssociationScheme.multiplicity (E i)` and directly for `(E i).rank`.
4. **Log-concavity and Corollaries 1.2 & 1.3**:
   * `isLogConcaveFin_multiplicity`: log-concavity $m_{i-1} m_{i+1} \le m_i^2$ of
     $(m_0, \dots, m_d)$ (Abstract and line 199).
   * `bannai_ito_multiplicity_unimodal` / `bannai_ito_rank_unimodal`: **Corollary 1.2**
     (`\label{cor:bannai-ito}`, Bannai–Ito multiplicity conjecture, unimodality of
     $m_0, \dots, m_d$).
   * `multiplicity_le_of_le_of_add_le` and `stanton_multiplicity_inequalities` /
     `stanton_rank_inequalities`: **Corollary 1.3** (`\label{cor:stanton}`, Stanton's conjecture,
     $m_i \le m_{i+1}$ and $m_i \le m_{d-i}$ for $0 \le i < \lceil d / 2 \rceil$).
   * `not_isQPolynomial_of_multiplicity_two_sq_lt`: parameter nonexistence criterion $m_2^2 < m_1
     m_3$ (lines 218–230).
   * Concrete intended-domain joint verification on `completeSchemeIdempotent` ($d = 1$) and the
     $2$-class Hamming scheme $H(2, 2)$ (`cycleFourSchemeIdempotent`, $d = 2$).

## Main declarations

* `Papers.arxiv_2609_12573.normalizedProjMatrix`,
  `Papers.arxiv_2609_12573.tripartiteProjDensity`,
  `Papers.arxiv_2609_12573.blockSubsetEntropy`,
  `Papers.arxiv_2609_12573.blockSubsetEntropy_eq_log_multiplicity`:
  normalized projection density states, tripartite marginals, and $S_J = \log m_j$.
* `Papers.arxiv_2609_12573.multiplicity_mul_ge_of_ssa`,
  `Papers.arxiv_2609_12573.multiplicity_mul_ge_of_wm`,
  `Papers.arxiv_2609_12573.main_multiplicity_inequalities`,
  `Papers.arxiv_2609_12573.main_rank_inequalities`:
  Theorem 1.1 (`\label{thm:main}`, `\label{eq:intro-ssa}`, `\label{eq:intro-wm}`).
* `Papers.arxiv_2609_12573.isLogConcaveFin_multiplicity`,
  `Papers.arxiv_2609_12573.bannai_ito_multiplicity_unimodal`,
  `Papers.arxiv_2609_12573.bannai_ito_rank_unimodal`:
  log-concavity and Corollary 1.2 (`\label{cor:bannai-ito}`).
* `Papers.arxiv_2609_12573.multiplicity_le_of_le_of_add_le`,
  `Papers.arxiv_2609_12573.stanton_multiplicity_inequalities`,
  `Papers.arxiv_2609_12573.stanton_rank_inequalities`:
  Corollary 1.3 (`\label{cor:stanton}`).
* `Papers.arxiv_2609_12573.not_isQPolynomial_of_multiplicity_two_sq_lt`:
  nonexistence criterion for $m_2^2 < m_1 m_3$.

## Source correspondence

`arxiv.tex` (`arXiv:2609.12573`):
* `\label{thm:main}`, `\label{eq:intro-ssa}`, `\label{eq:intro-wm}` (Theorem 1.1, lines 183–191,
  proof lines 595–652) and `\label{eq:strong-subadditivity}`, `\label{eq:weak-monotonicity}`
  (lines 620–626): `tripartite_strongSubadditivity_and_weakMonotonicity`,
  `blockSubsetEntropy_eq_log_multiplicity`, `multiplicity_mul_ge_of_ssa`,
  `multiplicity_mul_ge_of_wm`, `main_multiplicity_inequalities`, `main_rank_inequalities`.
* Log-concavity (Abstract line 124 and line 199): `isLogConcaveFin_multiplicity`.
* `\label{cor:bannai-ito}` (Corollary 1.2, lines 202–204):
  `bannai_ito_multiplicity_unimodal`, `bannai_ito_rank_unimodal`.
* `\label{cor:stanton}` (line 206 and Corollary 1.3, lines 209–216):
  `multiplicity_le_of_le_of_add_le`, `stanton_multiplicity_inequalities`,
  `stanton_rank_inequalities`.
* Four-class nonexistence criterion (lines 218–230):
  `not_isQPolynomial_of_multiplicity_two_sq_lt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_12573

open scoped Matrix BigOperators
open AssociationScheme

/-! ### Section 3.3: Normalized Projection Density States and Coordinate-Permuted Marginals -/

section NormalizedProjectorMarginals

/-- Normalized projection matrix $m_t^{-1} \mathsf{P}_t \in
\mathrm{Mat}_{\mathfrak{X}^t}(\mathbb{R})$ for $0 \le t \le d$ (and $0$ for $t > d$). -/
def normalizedProjMatrix {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (t : ℕ) :
    Matrix (Fin t → X) (Fin t → X) ℝ :=
  if htd : t ≤ d then
    (AssociationScheme.multiplicity (E ⟨t, Nat.lt_succ_of_le htd⟩) : ℝ)⁻¹ • projMatrix E t
  else 0

/-- Definitional unfolding of `normalizedProjMatrix`. -/
lemma normalizedProjMatrix_def {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (t : ℕ) :
    normalizedProjMatrix E t =
      if htd : t ≤ d then
        (AssociationScheme.multiplicity (E ⟨t, Nat.lt_succ_of_le htd⟩) : ℝ)⁻¹ • projMatrix E t
      else 0 := by rfl

lemma normalizedProjMatrix_of_le {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) {t : ℕ} (htd : t ≤ d) :
    normalizedProjMatrix E t =
      (AssociationScheme.multiplicity (E ⟨t, Nat.lt_succ_of_le htd⟩) : ℝ)⁻¹ • projMatrix E t := by
  simp [normalizedProjMatrix, htd]

/-- Coordinate invariance of $m_t^{-1} \mathsf{P}_t$ for $0 \le t \le d$. -/
theorem isCoordinateInvariant_normalizedProjMatrix {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) {t : ℕ} (htd : t ≤ d) :
    IsCoordinateInvariant (normalizedProjMatrix E t) := by
  rw [isCoordinateInvariant_iff]
  intro σ x y
  rw [normalizedProjMatrix_of_le E htd]
  simp only [Matrix.smul_apply,
    (isCoordinateInvariant_iff.mp (isCoordinateInvariant_projMatrix E htd)) σ x y]

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]

/-- For $0 \le t \le d$, $m_t^{-1} \mathsf{P}_t$ is a density matrix (positive semidefinite of
trace $1$, line 612). -/
theorem isDensityMatrix_normalizedProjMatrix {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {t : ℕ} (htd : t ≤ d) :
    (normalizedProjMatrix E t).IsDensityMatrix := by
  rw [normalizedProjMatrix_of_le E htd, Matrix.isDensityMatrix_iff]
  have hm_pos : (0 : ℝ) < AssociationScheme.multiplicity (E ⟨t, Nat.lt_succ_of_le htd⟩) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos ⟨t, Nat.lt_succ_of_le htd⟩)
  refine ⟨(projMatrix_posSemidef hsym hQ htd).smul (inv_nonneg.mpr hm_pos.le), ?_⟩
  rw [Matrix.trace_smul, trace_projMatrix_eq_multiplicity hsym hQ htd, smul_eq_mul,
    inv_mul_cancel₀ hm_pos.ne']

/-- Von Neumann entropy of the normalized projection state $m_t^{-1} \mathsf{P}_t$ equals
$\log m_t$ (lines 641–642). -/
theorem vonNeumannEntropy_normalizedProjMatrix {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {t : ℕ} (htd : t ≤ d) :
    (normalizedProjMatrix E t).vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨t, Nat.lt_succ_of_le htd⟩)) := by
  rw [normalizedProjMatrix_of_le E htd]
  have htr : RCLike.re (projMatrix E t).trace =
      (AssociationScheme.multiplicity (E ⟨t, Nat.lt_succ_of_le htd⟩) : ℝ) := by
    simp [trace_projMatrix_eq_multiplicity hsym hQ htd]
  have hm_pos : (0 : ℝ) < AssociationScheme.multiplicity (E ⟨t, Nat.lt_succ_of_le htd⟩) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos ⟨t, Nat.lt_succ_of_le htd⟩)
  have hent := (projMatrix_isHermitian E t).vonNeumannEntropy_inv_re_trace_smul_of_isIdempotentElem
    (projMatrix_mul_self hsym hQ htd) (htr ▸ hm_pos)
  rwa [htr] at hent

/-- Normalized telescoping partial trace identity (line 639): for $0 \le r \le t \le d$,
$\mathrm{Tr}_{t - r}(m_t^{-1} \mathsf{P}_t) = m_r^{-1} \mathsf{P}_r$. -/
theorem partialTraceTail_normalizedProjMatrix {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {r t : ℕ} (hrt : r ≤ t) (htd : t ≤ d) :
    partialTraceTail (t - r) (normalizedProjMatrix E t) =
      (normalizedProjMatrix E r).submatrix
        (Equiv.arrowCongr (finCongr (Nat.sub_sub_self hrt)) (Equiv.refl X))
        (Equiv.arrowCongr (finCongr (Nat.sub_sub_self hrt)) (Equiv.refl X)) := by
  rw [normalizedProjMatrix_of_le E htd, normalizedProjMatrix_of_le E (hrt.trans htd),
    partialTraceTail_smul, partialTraceTail_projMatrix hsym hQ hrt htd, smul_smul,
    Matrix.submatrix_smul]
  have hmt_ne : (AssociationScheme.multiplicity (E ⟨t, Nat.lt_succ_of_le htd⟩) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hE.multiplicity_pos ⟨t, Nat.lt_succ_of_le htd⟩).ne'
  have hmr_ne : (AssociationScheme.multiplicity (E ⟨r, by omega⟩) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hE.multiplicity_pos ⟨r, by omega⟩).ne'
  congr 1
  field_simp [hmt_ne, hmr_ne]

/-- Equivalence $(\alpha \times \beta) \simeq \mathfrak{X}^t$ induced by subsystem equivalences
$e_\alpha : \alpha \simeq \mathfrak{X}^r$, $e_\beta : \beta \simeq \mathfrak{X}^s$, and a coordinate
bijection $\pi : \mathrm{Fin}\,r \oplus \mathrm{Fin}\,s \simeq \mathrm{Fin}\,t$. -/
def sumCoordEquiv (X : Type*) {r s t : ℕ} (π : Fin r ⊕ Fin s ≃ Fin t)
    {α β : Type*} (eα : α ≃ (Fin r → X)) (eβ : β ≃ (Fin s → X)) :
    (α × β) ≃ (Fin t → X) where
  toFun p k := Sum.elim (eα p.1) (eβ p.2) (π.symm k)
  invFun f := (eα.symm (fun i ↦ f (π (Sum.inl i))), eβ.symm (fun j ↦ f (π (Sum.inr j))))
  left_inv := fun ⟨u, w⟩ ↦ by
    simp
  right_inv f := by
    ext k
    obtain ⟨q, rfl⟩ := π.surjective k
    cases q <;> simp

@[simp] lemma sumCoordEquiv_apply {X : Type*} {r s t : ℕ} (π : Fin r ⊕ Fin s ≃ Fin t)
    {α β : Type*} (eα : α ≃ (Fin r → X)) (eβ : β ≃ (Fin s → X)) (u : α) (w : β) (k : Fin t) :
    sumCoordEquiv X π eα eβ (u, w) k = Sum.elim (eα u) (eβ w) (π.symm k) := by rfl

private lemma finAppend_eq_sumElim_finSumFinEquiv_symm {Y : Type*} {r s : ℕ}
    (x : Fin r → Y) (z : Fin s → Y) (k : Fin (r + s)) :
    Fin.append x z k = Sum.elim x z (finSumFinEquiv.symm k) := by
  obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective k
  rcases q with i | j
  · simp [finSumFinEquiv_apply_left, Fin.append_left]
  · simp [finSumFinEquiv_apply_right, Fin.append_right]

/-- Moving any $r$ chosen coordinates of a coordinate-invariant matrix $K \in
\mathrm{Mat}_{\mathfrak{X}^t}(\mathbb{R})$ to the front and tracing out the remaining $s = t - r$
coordinates yields $\mathrm{Tr}_s(K)$ (lines 629–638). -/
theorem partialTraceRight_of_isCoordinateInvariant {Y : Type*} [Fintype Y]
    {r s t : ℕ} (hrst : r + s = t) (π : Fin r ⊕ Fin s ≃ Fin t)
    {α β : Type*} [Fintype β]
    (eα : α ≃ (Fin r → Y)) (eβ : β ≃ (Fin s → Y))
    {Φ : (α × β) ≃ (Fin t → Y)}
    (hΦ : ∀ (u : α) (w : β) (k : Fin t), Φ (u, w) k = Sum.elim (eα u) (eβ w) (π.symm k))
    {K : Matrix (Fin t → Y) (Fin t → Y) ℝ} (hK : IsCoordinateInvariant K) :
    (K.submatrix Φ Φ).partialTraceRight =
      (partialTraceTail s K).submatrix
        (eα.trans (Equiv.arrowCongr (finCongr (by omega : r = t - s)) (Equiv.refl Y)))
        (eα.trans (Equiv.arrowCongr (finCongr (by omega : r = t - s)) (Equiv.refl Y))) := by
  let π₀ : Fin r ⊕ Fin s ≃ Fin t := finSumFinEquiv.trans (finCongr hrst)
  let σ : Equiv.Perm (Fin t) := π₀.symm.trans π
  have hperm : ∀ (x : Fin r → Y) (z : Fin s → Y),
      (fun k : Fin t ↦ Sum.elim x z (π.symm k)) =
        coordAct σ (Fin.append x z ∘ Fin.cast hrst.symm) := fun x z ↦ by
    ext k
    have hsymm : π₀.symm (σ.symm k) = π.symm k := by
      simp [σ]
    rw [coordAct_apply, Function.comp_apply, finAppend_eq_sumElim_finSumFinEquiv_symm]
    change Sum.elim x z (π.symm k) = Sum.elim x z (π₀.symm (σ.symm k))
    rw [hsymm]
  ext u₁ u₂
  rw [Matrix.partialTraceRight_apply, Matrix.submatrix_apply,
    partialTraceTail_apply (by omega : s ≤ t)]
  rw [← eβ.symm.sum_comp]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h1 : Φ (u₁, eβ.symm z) = coordAct σ (Fin.append (eα u₁) z ∘ Fin.cast hrst.symm) := by
    ext k
    rw [hΦ, eβ.apply_symm_apply]
    exact congr_fun (hperm (eα u₁) z) k
  have h2 : Φ (u₂, eβ.symm z) = coordAct σ (Fin.append (eα u₂) z ∘ Fin.cast hrst.symm) := by
    ext k
    rw [hΦ, eβ.apply_symm_apply]
    exact congr_fun (hperm (eα u₂) z) k
  simp only [Matrix.submatrix_apply]
  rw [h1, h2, (isCoordinateInvariant_iff.mp hK) σ]
  have hc : ∀ x : Fin r → Y,
      (Fin.append (Equiv.arrowCongr (finCongr (by omega : r = t - s)) (Equiv.refl Y) x) z ∘
        Fin.cast (by omega : t = (t - s) + s)) =
        (Fin.append x z ∘ Fin.cast hrst.symm) := fun x ↦ by
    ext k
    by_cases hk : k.val < r
    · have hL : (Fin.cast (by omega : t = (t - s) + s) k) = Fin.castAdd s ⟨k.val, by omega⟩ :=
        Fin.ext rfl
      have hR : (Fin.cast hrst.symm k) = Fin.castAdd s ⟨k.val, hk⟩ := Fin.ext rfl
      rw [Function.comp_apply, Function.comp_apply, hL, hR, Fin.append_left, Fin.append_left]
      rfl
    · have hL : (Fin.cast (by omega : t = (t - s) + s) k) =
          Fin.natAdd (t - s) ⟨k.val - r, by omega⟩ := by ext; simp; omega
      have hR : (Fin.cast hrst.symm k) = Fin.natAdd r ⟨k.val - r, by omega⟩ := by
        ext; simp; omega
      rw [Function.comp_apply, Function.comp_apply, hL, hR, Fin.append_right, Fin.append_right]
  exact congrArg₂ K (hc (eα u₁)).symm (hc (eα u₂)).symm

/-- Reduced density matrix and von Neumann entropy of $m_t^{-1} \mathsf{P}_t$ under any
coordinate-permuted bipartite splitting $\Phi : \alpha \times \beta \simeq \mathfrak{X}^t$
(lines 636–642). -/
theorem partialTraceRight_normalizedProjMatrix_of_equiv {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {r s t : ℕ} (hrst : r + s = t) (htd : t ≤ d) (π : Fin r ⊕ Fin s ≃ Fin t)
    {α β : Type*} [Fintype β]
    (eα : α ≃ (Fin r → X)) (eβ : β ≃ (Fin s → X))
    {Φ : (α × β) ≃ (Fin t → X)}
    (hΦ : ∀ (u : α) (w : β) (k : Fin t), Φ (u, w) k = Sum.elim (eα u) (eβ w) (π.symm k)) :
    ((normalizedProjMatrix E t).submatrix Φ Φ).partialTraceRight =
      (normalizedProjMatrix E r).submatrix eα eα := by
  have hrt : r ≤ t := by omega
  have hs_eq : s = t - r := by omega
  subst hs_eq
  rw [partialTraceRight_of_isCoordinateInvariant hrst π eα eβ hΦ
    (isCoordinateInvariant_normalizedProjMatrix E htd),
    partialTraceTail_normalizedProjMatrix hsym hQ hrt htd]
  ext u₁ u₂
  simp only [Matrix.submatrix_apply, Equiv.trans_apply]
  have hid : ∀ x : Fin r → X,
      Equiv.arrowCongr (finCongr (Nat.sub_sub_self hrt)) (Equiv.refl X)
        (Equiv.arrowCongr (finCongr (by omega : r = t - (t - r))) (Equiv.refl X) x) = x :=
    fun x ↦ by ext i; rfl
  rw [hid (eα u₁), hid (eα u₂)]

/-- Entropy corollary of `partialTraceRight_normalizedProjMatrix_of_equiv`: the reduced density
matrix on $\alpha \simeq \mathfrak{X}^r$ has von Neumann entropy $\log m_r$. -/
theorem vonNeumannEntropy_partialTraceRight_normalizedProjMatrix_of_equiv
    {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {r s t : ℕ} (hrst : r + s = t) (htd : t ≤ d) (π : Fin r ⊕ Fin s ≃ Fin t)
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (eα : α ≃ (Fin r → X)) (eβ : β ≃ (Fin s → X))
    {Φ : (α × β) ≃ (Fin t → X)}
    (hΦ : ∀ (u : α) (w : β) (k : Fin t), Φ (u, w) k = Sum.elim (eα u) (eβ w) (π.symm k)) :
    (((normalizedProjMatrix E t).submatrix Φ Φ).partialTraceRight).vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨r, by omega⟩)) := by
  rw [partialTraceRight_normalizedProjMatrix_of_equiv hsym hQ hrst htd π eα eβ hΦ,
    Matrix.vonNeumannEntropy_submatrix_equiv eα,
    vonNeumannEntropy_normalizedProjMatrix hsym hQ (by omega)]

end NormalizedProjectorMarginals

/-! ### Section 3.3: Tripartite Splitting $\mathfrak{X}^a \times \mathfrak{X}^b \times
\mathfrak{X}^c$, Block-Subset Entropy $S_J = \log m_j$, and Proof of Theorem 1.1 -/

section TripartiteAndMainProof

/-- Coordinate sizes $(a, b, c)$ of the three blocks $\mathfrak{X}_1 = \mathfrak{X}^a$,
$\mathfrak{X}_2 = \mathfrak{X}^b$, $\mathfrak{X}_3 = \mathfrak{X}^c$ (lines 599–603). -/
def tripartiteBlockSize (a b c : ℕ) : Fin 3 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] lemma tripartiteBlockSize_zero (a b c : ℕ) : tripartiteBlockSize a b c 0 = a := by rfl
@[simp] lemma tripartiteBlockSize_one (a b c : ℕ) : tripartiteBlockSize a b c 1 = b := by rfl
@[simp] lemma tripartiteBlockSize_two (a b c : ℕ) : tripartiteBlockSize a b c 2 = c := by rfl

/-- The $i$-th block
$\mathfrak{X}_{i + 1} = \mathfrak{X}^{\mathrm{tripartiteBlockSize}\,a\,b\,c\,i}$ for
$i \in \mathrm{Fin}\,3$. -/
abbrev tripartiteBlock (X : Type*) (a b c : ℕ) (i : Fin 3) : Type _ :=
  Fin (tripartiteBlockSize a b c i) → X

/-- Natural coordinate bijection $\mathrm{Fin}\,a \oplus (\mathrm{Fin}\,b \oplus \mathrm{Fin}\,c)
\simeq \mathrm{Fin}\,(a + b + c)$. -/
def tripartiteCoordEquiv (a b c : ℕ) :
    (Fin a ⊕ (Fin b ⊕ Fin c)) ≃ Fin (a + b + c) :=
  ((Equiv.sumAssoc (Fin a) (Fin b) (Fin c)).symm.trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin c)))).trans finSumFinEquiv

/-- Natural concatenation bijection $\mathfrak{X}^a \times \mathfrak{X}^b \times \mathfrak{X}^c
\simeq \mathfrak{X}^{a + b + c}$ (line 604). -/
def tripartiteSplitEquiv (X : Type*) (a b c : ℕ) :
    ((Fin a → X) × (Fin b → X) × (Fin c → X)) ≃ (Fin (a + b + c) → X) where
  toFun p k := Sum.elim p.1 (Sum.elim p.2.1 p.2.2) ((tripartiteCoordEquiv a b c).symm k)
  invFun f :=
    (fun i ↦ f (tripartiteCoordEquiv a b c (Sum.inl i)),
     fun j ↦ f (tripartiteCoordEquiv a b c (Sum.inr (Sum.inl j))),
     fun l ↦ f (tripartiteCoordEquiv a b c (Sum.inr (Sum.inr l))))
  left_inv := fun ⟨x₁, x₂, x₃⟩ ↦ by simp
  right_inv f := by
    ext k
    obtain ⟨q, rfl⟩ := (tripartiteCoordEquiv a b c).surjective k
    rcases q with i | (j | l) <;> simp

/-- Tripartite density matrix $m_t^{-1} \mathsf{P}_t$ ($t = a + b + c$) viewed on
$\mathfrak{X}^a \times \mathfrak{X}^b \times \mathfrak{X}^c$ (lines 604, 612). -/
def tripartiteProjDensity {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (a b c : ℕ) :
    Matrix ((Fin a → X) × (Fin b → X) × (Fin c → X))
      ((Fin a → X) × (Fin b → X) × (Fin c → X)) ℝ :=
  (normalizedProjMatrix E (a + b + c)).submatrix
    (tripartiteSplitEquiv X a b c) (tripartiteSplitEquiv X a b c)

/-- Equivalence between `Fin 3`-indexed block tuples and $\mathfrak{X}^{a + b + c}$. -/
def tripartiteBlockSplitEquiv (X : Type*) (a b c : ℕ) :
    ((i : Fin 3) → tripartiteBlock X a b c i) ≃ (Fin (a + b + c) → X) :=
  ({ toFun := fun f ↦ (f 0, f 1, f 2)
     invFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
     left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
     right_inv := fun ⟨_, _, _⟩ ↦ rfl } :
      ((i : Fin 3) → tripartiteBlock X a b c i) ≃
        ((Fin a → X) × (Fin b → X) × (Fin c → X))).trans (tripartiteSplitEquiv X a b c)

/-- Normalized projection matrix $m_t^{-1} \mathsf{P}_t$ viewed on the `Fin 3`-indexed product
$\prod_{i \in \mathrm{Fin}\,3} \mathfrak{X}_{i + 1}$. -/
def tripartiteBlockDensity {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (a b c : ℕ) :
    Matrix ((i : Fin 3) → tripartiteBlock X a b c i)
      ((i : Fin 3) → tripartiteBlock X a b c i) ℝ :=
  (normalizedProjMatrix E (a + b + c)).submatrix
    (tripartiteBlockSplitEquiv X a b c) (tripartiteBlockSplitEquiv X a b c)

/-- Block-subset von Neumann entropy $S_J := h\bigl(\mathrm{Tr}_{\overline{J}}(m_t^{-1}
\mathsf{P}_t)\bigr)$ for $J \subseteq \{0, 1, 2\}$ (lines 614–616). -/
def blockSubsetEntropy {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (a b c : ℕ) (J : Finset (Fin 3)) : ℝ :=
  (partialTraceSubset Jᶜ (tripartiteBlockDensity E a b c)).vonNeumannEntropy

private def sigmaArrowEquivPi {ι : Type*} {κ : ι → Type*} (Y : Type*) :
    ((i : ι) → κ i → Y) ≃ ((Σ i, κ i) → Y) where
  toFun f p := f p.1 p.2
  invFun g i j := g ⟨i, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] private lemma sigmaArrowEquivPi_apply {ι : Type*} {κ : ι → Type*} (Y : Type*)
    (f : (i : ι) → κ i → Y) (p : Σ i, κ i) :
    sigmaArrowEquivPi Y f p = f p.1 p.2 := by rfl

@[simp] private lemma sigmaArrowEquivPi_symm_apply {ι : Type*} {κ : ι → Type*} (Y : Type*)
    (g : (Σ i, κ i) → Y) (i : ι) (j : κ i) :
    (sigmaArrowEquivPi Y).symm g i j = g ⟨i, j⟩ := by rfl

private lemma partialTraceLeft_eq_partialTraceRight_submatrix {m n R : Type*}
    [Fintype m] [AddCommMonoid R] (M : Matrix (m × n) (m × n) R) :
    M.partialTraceLeft =
      (M.submatrix (Equiv.prodComm n m) (Equiv.prodComm n m)).partialTraceRight := by
  ext i j
  simp [Matrix.partialTraceLeft_apply, Matrix.partialTraceRight_apply]

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]

/-- For $a + b + c \le d$, `tripartiteProjDensity E a b c` is a density matrix (line 612). -/
theorem isDensityMatrix_tripartiteProjDensity {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {a b c : ℕ} (habc : a + b + c ≤ d) :
    (tripartiteProjDensity E a b c).IsDensityMatrix := by
  rw [tripartiteProjDensity, Matrix.isDensityMatrix_submatrix_equiv]
  exact isDensityMatrix_normalizedProjMatrix hsym hQ habc

/-- **Lieb–Ruskai strong subadditivity (`\label{eq:strong-subadditivity}`) and weak monotonicity
(`\label{eq:weak-monotonicity}`)** applied to `ρ = tripartiteProjDensity E a b c` (lines
617–626). -/
theorem tripartite_strongSubadditivity_and_weakMonotonicity {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {a b c : ℕ} (habc : a + b + c ≤ d) :
    let ρ := tripartiteProjDensity E a b c
    let α := Fin a → X
    let β := Fin b → X
    let γ := Fin c → X
    (ρ.vonNeumannEntropy + ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy ≤
      ((ρ.submatrix (Equiv.prodAssoc α β γ)
        (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy +
        ρ.partialTraceLeft.vonNeumannEntropy) ∧
    (ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy +
        ρ.partialTraceLeft.partialTraceLeft.vonNeumannEntropy ≤
      ((ρ.submatrix (Equiv.prodAssoc α β γ)
        (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy +
        ((ρ.submatrix
          ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
          ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
          ).partialTraceRight).vonNeumannEntropy) := by
  have hdm := isDensityMatrix_tripartiteProjDensity hsym hQ habc
  exact ⟨hdm.strongSubadditivity, hdm.weakMonotonicity_swap⟩

/-- **General subset-entropy evaluation $S_J = \log m_j$** (lines 629–642): for every subset
$J \subseteq \mathrm{Fin}\,3$ with total coordinate count
$j = \sum_{i \in J} \mathrm{tripartiteBlockSize}\,a\,b\,c\,i \le a + b + c \le d$,
$S_J = h(\mathrm{Tr}_{\overline{J}}(m_t^{-1} \mathsf{P}_t)) = \log m_j$. -/
theorem blockSubsetEntropy_eq_log_multiplicity {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {a b c : ℕ} (habc : a + b + c ≤ d) (J : Finset (Fin 3)) :
    blockSubsetEntropy E a b c J =
      Real.log (AssociationScheme.multiplicity
        (E ⟨∑ i ∈ J, tripartiteBlockSize a b c i, by
          have hle : ∑ i ∈ J, tripartiteBlockSize a b c i ≤
              ∑ i : Fin 3, tripartiteBlockSize a b c i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun _ _ _ ↦ Nat.zero_le _
          rw [Fin.sum_univ_three] at hle
          simp only [tripartiteBlockSize_zero, tripartiteBlockSize_one,
            tripartiteBlockSize_two] at hle
          omega⟩)) := by
  let n := tripartiteBlockSize a b c
  let r := ∑ i ∈ J, n i
  let s := ∑ i ∈ Jᶜ, n i
  have hrst : r + s = a + b + c := by
    have hsum := Finset.sum_add_sum_compl J n
    rw [Fin.sum_univ_three] at hsum
    simp only [n, tripartiteBlockSize_zero, tripartiteBlockSize_one,
      tripartiteBlockSize_two] at hsum
    omega
  have hcard_in : Fintype.card (Σ i : {i : Fin 3 // i ∉ Jᶜ}, Fin (n i.1)) = r := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have heq : (Finset.univ : Finset {i : Fin 3 // i ∉ Jᶜ}).sum (fun i ↦ n i.1) =
        ∑ i ∈ J, n i := by
      refine Finset.sum_bij (fun i _ ↦ i.1)
        (fun i _ ↦ by simpa using i.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, by simpa using hi⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    exact heq
  have hcard_out : Fintype.card (Σ i : {i : Fin 3 // i ∈ Jᶜ}, Fin (n i.1)) = s := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort Jᶜ n
  let e_in : (Σ i : {i : Fin 3 // i ∉ Jᶜ}, Fin (n i.1)) ≃ Fin r :=
    Fintype.equivOfCardEq (hcard_in.trans (Fintype.card_fin r).symm)
  let e_out : (Σ i : {i : Fin 3 // i ∈ Jᶜ}, Fin (n i.1)) ≃ Fin s :=
    Fintype.equivOfCardEq (hcard_out.trans (Fintype.card_fin s).symm)
  let eα : ((i : {i : Fin 3 // i ∉ Jᶜ}) → tripartiteBlock X a b c i.1) ≃ (Fin r → X) :=
    (sigmaArrowEquivPi X).trans (Equiv.arrowCongr e_in (Equiv.refl X))
  let eβ : ((i : {i : Fin 3 // i ∈ Jᶜ}) → tripartiteBlock X a b c i.1) ≃ (Fin s → X) :=
    (sigmaArrowEquivPi X).trans (Equiv.arrowCongr e_out (Equiv.refl X))
  let e_sig : (Σ i : Fin 3, Fin (n i)) ≃ Fin (a + b + c) :=
    { toFun := fun p ↦ match p with
        | ⟨0, k⟩ => tripartiteCoordEquiv a b c (Sum.inl k)
        | ⟨1, k⟩ => tripartiteCoordEquiv a b c (Sum.inr (Sum.inl k))
        | ⟨2, k⟩ => tripartiteCoordEquiv a b c (Sum.inr (Sum.inr k))
      invFun := fun k ↦ match (tripartiteCoordEquiv a b c).symm k with
        | Sum.inl p => ⟨0, p⟩
        | Sum.inr (Sum.inl p) => ⟨1, p⟩
        | Sum.inr (Sum.inr p) => ⟨2, p⟩
      left_inv := fun ⟨i, p⟩ ↦ by fin_cases i <;> simp
      right_inv := fun k ↦ by
        obtain ⟨q, rfl⟩ := (tripartiteCoordEquiv a b c).surjective k
        rcases q with p | (p | p) <;> simp }
  let e_split_sig :
      ((Σ i : {i : Fin 3 // i ∉ Jᶜ}, Fin (n i.1)) ⊕
        (Σ i : {i : Fin 3 // i ∈ Jᶜ}, Fin (n i.1))) ≃
        (Σ i : Fin 3, Fin (n i)) :=
    { toFun := fun q ↦ match q with
        | Sum.inl ⟨i, p⟩ => ⟨i.1, p⟩
        | Sum.inr ⟨i, p⟩ => ⟨i.1, p⟩
      invFun := fun ⟨i, p⟩ ↦
        if hi : i ∈ Jᶜ then Sum.inr ⟨⟨i, hi⟩, p⟩ else Sum.inl ⟨⟨i, hi⟩, p⟩
      left_inv := fun q ↦ by
        rcases q with ⟨⟨i, hi⟩, p⟩ | ⟨⟨i, hi⟩, p⟩ <;> simp [hi]
      right_inv := fun ⟨i, p⟩ ↦ by
        by_cases hi : i ∈ Jᶜ <;> simp [hi] }
  let π : Fin r ⊕ Fin s ≃ Fin (a + b + c) :=
    ((Equiv.sumCongr e_in.symm e_out.symm).trans e_split_sig).trans e_sig
  let Φ := (subsetSplitEquiv (tripartiteBlock X a b c) Jᶜ).symm.trans
    (tripartiteBlockSplitEquiv X a b c)
  have hsub :
      (tripartiteBlockDensity E a b c).submatrix
        (subsetSplitEquiv (tripartiteBlock X a b c) Jᶜ).symm
        (subsetSplitEquiv (tripartiteBlock X a b c) Jᶜ).symm =
      (normalizedProjMatrix E (a + b + c)).submatrix Φ Φ := by
    ext p q; rfl
  have hΦ : ∀ u w k, Φ (u, w) k = Sum.elim (eα u) (eβ w) (π.symm k) := fun u w k ↦ by
    obtain ⟨⟨i, p⟩, rfl⟩ := e_sig.surjective k
    have hL : Φ (u, w) (e_sig ⟨i, p⟩) =
        (subsetSplitEquiv (tripartiteBlock X a b c) Jᶜ).symm (u, w) i p := by
      fin_cases i <;>
        simp [Φ, tripartiteBlockSplitEquiv, tripartiteSplitEquiv, e_sig] <;> rfl
    rw [hL]
    by_cases hi : i ∈ Jᶜ
    · simp [π, e_split_sig, subsetSplitEquiv_symm_apply, hi, Finset.mem_compl.mp hi,
        eβ, Equiv.arrowCongr]
    · simp [π, e_split_sig, subsetSplitEquiv_symm_apply, hi, Finset.notMem_compl.mp hi,
        eα, Equiv.arrowCongr]
  rw [blockSubsetEntropy, partialTraceSubset_def, hsub]
  exact vonNeumannEntropy_partialTraceRight_normalizedProjMatrix_of_equiv
    hsym hQ hrst habc π eα eβ hΦ

private def pairSplitEquiv (X : Type*) (r s : ℕ) :
    ((Fin r → X) × (Fin s → X)) ≃ (Fin (r + s) → X) :=
  sumCoordEquiv X finSumFinEquiv (Equiv.refl _) (Equiv.refl _)

private lemma tripartite_marginal_entropies {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {a b c : ℕ} (habc : a + b + c ≤ d) :
    let ρ := tripartiteProjDensity E a b c
    let α := Fin a → X
    let β := Fin b → X
    let γ := Fin c → X
    ρ.vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨a + b + c, Nat.lt_succ_of_le habc⟩)) ∧
    ((ρ.submatrix (Equiv.prodAssoc α β γ)
        (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨a + b, by omega⟩)) ∧
    ρ.partialTraceLeft.vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨b + c, by omega⟩)) ∧
    ((ρ.submatrix
        ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
        ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
        ).partialTraceRight).vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨a + c, by omega⟩)) ∧
    ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨b, by omega⟩)) ∧
    ρ.partialTraceLeft.partialTraceLeft.vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨c, by omega⟩)) := by
  let α := Fin a → X
  let β := Fin b → X
  let γ := Fin c → X
  have hABC : (tripartiteProjDensity E a b c).vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨a + b + c, Nat.lt_succ_of_le habc⟩)) := by
    rw [tripartiteProjDensity, Matrix.vonNeumannEntropy_submatrix_equiv,
      vonNeumannEntropy_normalizedProjMatrix hsym hQ habc]
  -- Marginal AB:
  let Φ_AB : ((α × β) × γ) ≃ (Fin (a + b + c) → X) :=
    (Equiv.prodAssoc α β γ).trans (tripartiteSplitEquiv X a b c)
  have hsub_AB : (tripartiteProjDensity E a b c).submatrix
      (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ) =
      (normalizedProjMatrix E (a + b + c)).submatrix Φ_AB Φ_AB := by ext p q; rfl
  have hΦ_AB : ∀ u w k,
      Φ_AB (u, w) k = Sum.elim (pairSplitEquiv X a b u) w (finSumFinEquiv.symm k) := by
    intro ⟨x₁, x₂⟩ x₃ k
    obtain ⟨q, rfl⟩ := (tripartiteCoordEquiv a b c).surjective k
    rcases q with i | (j | l) <;> simp [Φ_AB, tripartiteSplitEquiv, tripartiteCoordEquiv,
      pairSplitEquiv]
  have hAB : (((tripartiteProjDensity E a b c).submatrix (Equiv.prodAssoc α β γ)
      (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨a + b, by omega⟩)) := by
    rw [hsub_AB]
    exact vonNeumannEntropy_partialTraceRight_normalizedProjMatrix_of_equiv
      hsym hQ rfl habc finSumFinEquiv (pairSplitEquiv X a b) (Equiv.refl γ) hΦ_AB
  -- Marginal BC (and its matrix form for B and C):
  let π_BC : Fin (b + c) ⊕ Fin a ≃ Fin (a + b + c) :=
    ((Equiv.sumComm (Fin (b + c)) (Fin a)).trans
      (Equiv.sumCongr (Equiv.refl (Fin a)) finSumFinEquiv.symm)).trans
      (tripartiteCoordEquiv a b c)
  let Φ_BC : ((β × γ) × α) ≃ (Fin (a + b + c) → X) :=
    (Equiv.prodComm (β × γ) α).trans (tripartiteSplitEquiv X a b c)
  have hsub_BC : (tripartiteProjDensity E a b c).submatrix
      (Equiv.prodComm (β × γ) α) (Equiv.prodComm (β × γ) α) =
      (normalizedProjMatrix E (a + b + c)).submatrix Φ_BC Φ_BC := by ext p q; rfl
  have hΦ_BC : ∀ u w k,
      Φ_BC (u, w) k = Sum.elim (pairSplitEquiv X b c u) w (π_BC.symm k) := by
    intro ⟨x₂, x₃⟩ x₁ k
    obtain ⟨q, rfl⟩ := (tripartiteCoordEquiv a b c).surjective k
    rcases q with i | (j | l) <;>
      simp [Φ_BC, π_BC, tripartiteSplitEquiv, pairSplitEquiv]
  have hmat_BC : (tripartiteProjDensity E a b c).partialTraceLeft =
      (normalizedProjMatrix E (b + c)).submatrix (pairSplitEquiv X b c) (pairSplitEquiv X b c) := by
    rw [partialTraceLeft_eq_partialTraceRight_submatrix (tripartiteProjDensity E a b c), hsub_BC]
    exact partialTraceRight_normalizedProjMatrix_of_equiv
      hsym hQ (by omega : (b + c) + a = a + b + c) habc π_BC
      (pairSplitEquiv X b c) (Equiv.refl α) hΦ_BC
  have hBC : (tripartiteProjDensity E a b c).partialTraceLeft.vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨b + c, by omega⟩)) := by
    rw [hmat_BC, Matrix.vonNeumannEntropy_submatrix_equiv,
      vonNeumannEntropy_normalizedProjMatrix hsym hQ (by omega)]
  -- Marginal AC:
  let e_ac_sum : (Fin a ⊕ Fin c) ⊕ Fin b ≃ Fin a ⊕ (Fin b ⊕ Fin c) :=
    { toFun := fun q ↦ match q with
        | Sum.inl (Sum.inl i) => Sum.inl i
        | Sum.inl (Sum.inr l) => Sum.inr (Sum.inr l)
        | Sum.inr j => Sum.inr (Sum.inl j)
      invFun := fun q ↦ match q with
        | Sum.inl i => Sum.inl (Sum.inl i)
        | Sum.inr (Sum.inl j) => Sum.inr j
        | Sum.inr (Sum.inr l) => Sum.inl (Sum.inr l)
      left_inv := fun q ↦ by rcases q with (i | l) | j <;> rfl
      right_inv := fun q ↦ by rcases q with i | (j | l) <;> rfl }
  let π_AC : Fin (a + c) ⊕ Fin b ≃ Fin (a + b + c) :=
    ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin b))).trans e_ac_sum).trans
      (tripartiteCoordEquiv a b c)
  let e_AC_prod : (α × γ) × β ≃ α × β × γ :=
    (Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β))
  let Φ_AC : ((α × γ) × β) ≃ (Fin (a + b + c) → X) :=
    e_AC_prod.trans (tripartiteSplitEquiv X a b c)
  have hsub_AC : (tripartiteProjDensity E a b c).submatrix e_AC_prod e_AC_prod =
      (normalizedProjMatrix E (a + b + c)).submatrix Φ_AC Φ_AC := by ext p q; rfl
  have hΦ_AC : ∀ u w k,
      Φ_AC (u, w) k = Sum.elim (pairSplitEquiv X a c u) w (π_AC.symm k) := by
    intro ⟨x₁, x₃⟩ x₂ k
    obtain ⟨q, rfl⟩ := (tripartiteCoordEquiv a b c).surjective k
    rcases q with i | (j | l) <;>
      simp [Φ_AC, e_AC_prod, π_AC, e_ac_sum, tripartiteSplitEquiv, pairSplitEquiv]
  have hAC : (((tripartiteProjDensity E a b c).submatrix e_AC_prod e_AC_prod).partialTraceRight
      ).vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨a + c, by omega⟩)) := by
    rw [hsub_AC]
    exact vonNeumannEntropy_partialTraceRight_normalizedProjMatrix_of_equiv
      hsym hQ (by omega : (a + c) + b = a + b + c) habc π_AC
      (pairSplitEquiv X a c) (Equiv.refl β) hΦ_AC
  -- Marginal B (right partial trace of ρ_{BC}):
  have hB : (tripartiteProjDensity E a b c).partialTraceLeft.partialTraceRight.vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨b, by omega⟩)) := by
    rw [hmat_BC]
    exact vonNeumannEntropy_partialTraceRight_normalizedProjMatrix_of_equiv
      hsym hQ rfl (by omega : b + c ≤ d) finSumFinEquiv (Equiv.refl β) (Equiv.refl γ)
      (fun _ _ _ ↦ rfl)
  -- Marginal C (left partial trace of ρ_{BC}):
  let π_C : Fin c ⊕ Fin b ≃ Fin (b + c) := (Equiv.sumComm (Fin c) (Fin b)).trans finSumFinEquiv
  let Φ_C : (γ × β) ≃ (Fin (b + c) → X) := (Equiv.prodComm γ β).trans (pairSplitEquiv X b c)
  have hsub_C : ((normalizedProjMatrix E (b + c)).submatrix
      (pairSplitEquiv X b c) (pairSplitEquiv X b c)).submatrix
      (Equiv.prodComm γ β) (Equiv.prodComm γ β) =
      (normalizedProjMatrix E (b + c)).submatrix Φ_C Φ_C := by ext p q; rfl
  have hΦ_C : ∀ u w k, Φ_C (u, w) k = Sum.elim u w (π_C.symm k) := by
    intro x₃ x₂ k
    obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective k
    rcases q with j | l <;> simp [Φ_C, π_C, pairSplitEquiv]
  have hC : (tripartiteProjDensity E a b c).partialTraceLeft.partialTraceLeft.vonNeumannEntropy =
      Real.log (AssociationScheme.multiplicity (E ⟨c, by omega⟩)) := by
    rw [hmat_BC, partialTraceLeft_eq_partialTraceRight_submatrix _, hsub_C]
    exact vonNeumannEntropy_partialTraceRight_normalizedProjMatrix_of_equiv
      hsym hQ (by omega : c + b = b + c) (by omega : b + c ≤ d) π_C
      (Equiv.refl γ) (Equiv.refl β) hΦ_C
  exact ⟨hABC, hAB, hBC, hAC, hB, hC⟩

end TripartiteAndMainProof

/-! ### Section 1: Main Multiplicity Inequalities (`thm:main`) and Corollaries -/

section MainResults

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]

/-- **Theorem 1.1, first inequality (`\label{eq:intro-ssa}`)**: for any symmetric $d$-class
association scheme with $Q$-polynomial primitive idempotent ordering $E_0, \dots, E_d$ and all
$a, b, c \in \mathbb{N}$ with $a + b + c \le d$,
$m_b m_{a + b + c} \le m_{a + b} m_{b + c}$. -/
theorem multiplicity_mul_ge_of_ssa {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {a b c : ℕ} (habc : a + b + c ≤ d) :
    AssociationScheme.multiplicity (E ⟨b, by omega⟩) *
        AssociationScheme.multiplicity (E ⟨a + b + c, Nat.lt_succ_of_le habc⟩) ≤
      AssociationScheme.multiplicity (E ⟨a + b, by omega⟩) *
        AssociationScheme.multiplicity (E ⟨b + c, by omega⟩) := by
  have hssa := (tripartite_strongSubadditivity_and_weakMonotonicity hsym hQ habc).1
  obtain ⟨hABC, hAB, hBC, _, hB, _⟩ := tripartite_marginal_entropies hsym hQ habc
  rw [hABC, hB, hAB, hBC] at hssa
  have hpos_t : (0 : ℝ) < AssociationScheme.multiplicity (E ⟨a + b + c, Nat.lt_succ_of_le habc⟩) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos _)
  have hpos_b : (0 : ℝ) < AssociationScheme.multiplicity (E ⟨b, by omega⟩) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos _)
  have hpos_ab : (0 : ℝ) < AssociationScheme.multiplicity (E ⟨a + b, by omega⟩) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos _)
  have hpos_bc : (0 : ℝ) < AssociationScheme.multiplicity (E ⟨b + c, by omega⟩) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos _)
  have hlog : Real.log ((AssociationScheme.multiplicity (E ⟨b, by omega⟩) : ℝ) *
        (AssociationScheme.multiplicity (E ⟨a + b + c, Nat.lt_succ_of_le habc⟩) : ℝ)) ≤
      Real.log ((AssociationScheme.multiplicity (E ⟨a + b, by omega⟩) : ℝ) *
        (AssociationScheme.multiplicity (E ⟨b + c, by omega⟩) : ℝ)) := by
    rw [Real.log_mul hpos_b.ne' hpos_t.ne', Real.log_mul hpos_ab.ne' hpos_bc.ne']
    linarith
  have hreal := (Real.log_le_log_iff (mul_pos hpos_b hpos_t) (mul_pos hpos_ab hpos_bc)).mp hlog
  exact_mod_cast hreal

/-- **Theorem 1.1, second inequality (`\label{eq:intro-wm}`)**: for any symmetric $d$-class
association scheme with $Q$-polynomial primitive idempotent ordering $E_0, \dots, E_d$ and all
$a, b, c \in \mathbb{N}$ with $a + b + c \le d$,
$m_b m_c \le m_{a + b} m_{a + c}$. -/
theorem multiplicity_mul_ge_of_wm {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {a b c : ℕ} (habc : a + b + c ≤ d) :
    AssociationScheme.multiplicity (E ⟨b, by omega⟩) *
        AssociationScheme.multiplicity (E ⟨c, by omega⟩) ≤
      AssociationScheme.multiplicity (E ⟨a + b, by omega⟩) *
        AssociationScheme.multiplicity (E ⟨a + c, by omega⟩) := by
  have hwm := (tripartite_strongSubadditivity_and_weakMonotonicity hsym hQ habc).2
  obtain ⟨_, hAB, _, hAC, hB, hC⟩ := tripartite_marginal_entropies hsym hQ habc
  rw [hB, hC, hAB, hAC] at hwm
  have hpos_b : (0 : ℝ) < AssociationScheme.multiplicity (E ⟨b, by omega⟩) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos _)
  have hpos_c : (0 : ℝ) < AssociationScheme.multiplicity (E ⟨c, by omega⟩) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos _)
  have hpos_ab : (0 : ℝ) < AssociationScheme.multiplicity (E ⟨a + b, by omega⟩) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos _)
  have hpos_ac : (0 : ℝ) < AssociationScheme.multiplicity (E ⟨a + c, by omega⟩) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos _)
  have hlog : Real.log ((AssociationScheme.multiplicity (E ⟨b, by omega⟩) : ℝ) *
        (AssociationScheme.multiplicity (E ⟨c, by omega⟩) : ℝ)) ≤
      Real.log ((AssociationScheme.multiplicity (E ⟨a + b, by omega⟩) : ℝ) *
        (AssociationScheme.multiplicity (E ⟨a + c, by omega⟩) : ℝ)) := by
    rw [Real.log_mul hpos_b.ne' hpos_c.ne', Real.log_mul hpos_ab.ne' hpos_ac.ne']
    linarith
  have hreal := (Real.log_le_log_iff (mul_pos hpos_b hpos_c) (mul_pos hpos_ab hpos_ac)).mp hlog
  exact_mod_cast hreal

/-- **Theorem 1.1 (`\label{thm:main}`)**: for any symmetric $d$-class association scheme with
$Q$-polynomial primitive idempotent ordering $E_0, \dots, E_d$ and all non-negative integers
$a, b, c$ with $a + b + c \le d$, both $m_b m_{a + b + c} \le m_{a + b} m_{b + c}$
(`\label{eq:intro-ssa}`) and $m_b m_c \le m_{a + b} m_{a + c}$ (`\label{eq:intro-wm}`) hold. -/
theorem main_multiplicity_inequalities {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {a b c : ℕ} (habc : a + b + c ≤ d) :
    AssociationScheme.multiplicity (E ⟨b, by omega⟩) *
        AssociationScheme.multiplicity (E ⟨a + b + c, Nat.lt_succ_of_le habc⟩) ≤
      AssociationScheme.multiplicity (E ⟨a + b, by omega⟩) *
        AssociationScheme.multiplicity (E ⟨b + c, by omega⟩) ∧
    AssociationScheme.multiplicity (E ⟨b, by omega⟩) *
        AssociationScheme.multiplicity (E ⟨c, by omega⟩) ≤
      AssociationScheme.multiplicity (E ⟨a + b, by omega⟩) *
        AssociationScheme.multiplicity (E ⟨a + c, by omega⟩) :=
  ⟨multiplicity_mul_ge_of_ssa hsym hQ habc, multiplicity_mul_ge_of_wm hsym hQ habc⟩

/-- Rank formulation of **Theorem 1.1 (`\label{thm:main}`)** directly in terms of
$m_i = \mathrm{rank}(E_i)$: for all $a, b, c \in \mathbb{N}$ with $a + b + c \le d$,
$\mathrm{rank}(E_b)\,\mathrm{rank}(E_{a+b+c}) \le \mathrm{rank}(E_{a+b})\,\mathrm{rank}(E_{b+c})$
and $\mathrm{rank}(E_b)\,\mathrm{rank}(E_c) \le \mathrm{rank}(E_{a+b})\,\mathrm{rank}(E_{a+c})$. -/
theorem main_rank_inequalities {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {a b c : ℕ} (habc : a + b + c ≤ d) :
    (E ⟨b, by omega⟩).rank * (E ⟨a + b + c, Nat.lt_succ_of_le habc⟩).rank ≤
      (E ⟨a + b, by omega⟩).rank * (E ⟨b + c, by omega⟩).rank ∧
    (E ⟨b, by omega⟩).rank * (E ⟨c, by omega⟩).rank ≤
      (E ⟨a + b, by omega⟩).rank * (E ⟨a + c, by omega⟩).rank := by
  simp_rw [rank_idempotent_eq_multiplicity hE]
  exact main_multiplicity_inequalities hsym hQ habc

/-- **Log-concavity of multiplicities** (Abstract line 124 and line 199): taking $a = c = 1$ and
$b = k$ in `\label{eq:intro-ssa}` shows that the multiplicity sequence $(m_0, m_1, \dots, m_d)$ of
every symmetric $Q$-polynomial association scheme satisfies `IsLogConcaveFin`
($m_k m_{k + 2} \le m_{k + 1}^2$ for all $k + 2 \le d$). -/
theorem isLogConcaveFin_multiplicity {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial) :
    IsLogConcaveFin (fun i : Fin (d + 1) ↦ AssociationScheme.multiplicity (E i)) := by
  rw [isLogConcaveFin_iff]
  intro k hk
  have h := multiplicity_mul_ge_of_ssa hsym hQ (a := 1) (b := k) (c := 1) (by omega)
  have h1 : (⟨1 + k + 1, by omega⟩ : Fin (d + 1)) = ⟨k + 2, hk⟩ := Fin.ext (by simp; omega)
  have h2 : (⟨1 + k, by omega⟩ : Fin (d + 1)) = ⟨k + 1, by omega⟩ := Fin.ext (by simp; omega)
  rw [h1, h2, ← sq] at h
  exact h

/-- **Corollary 1.2: Bannai--Ito multiplicity conjecture (`\label{cor:bannai-ito}`)** (lines
202–204): for any $Q$-polynomial ordering $E_0, \dots, E_d$ of the primitive idempotents of a
symmetric association scheme, the multiplicity sequence $m_0, m_1, \dots, m_d$ is unimodal
(`IsUnimodalFin`). -/
theorem bannai_ito_multiplicity_unimodal {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ AssociationScheme.multiplicity (E i)) := by
  let aℤ : Fin (d + 1) → ℤ := fun i ↦ (AssociationScheme.multiplicity (E i) : ℤ)
  have ha0 : ∀ i : Fin (d + 1), 0 ≤ aℤ i := fun i ↦ Int.natCast_nonneg _
  have hnoz : HasNoInternalZerosFin aℤ :=
    hasNoInternalZerosFin_of_pos fun i ↦ Int.natCast_pos.mpr (hE.multiplicity_pos i)
  have hlc : IsLogConcaveFin aℤ := by
    rw [isLogConcaveFin_iff]
    intro k hk
    have h := (isLogConcaveFin_iff.mp (isLogConcaveFin_multiplicity hsym hQ)) k hk
    dsimp only [aℤ]
    exact_mod_cast h
  obtain ⟨k, hk⟩ := hlc.isUnimodalFin (Nat.succ_pos d) ha0 hnoz
  refine ⟨k, ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩⟩
  · exact Int.ofNat_le.mp (hk.1 i j hij hjk)
  · exact Int.ofNat_le.mp (hk.2 i j hki hij)

/-- Rank formulation of **Corollary 1.2 (`\label{cor:bannai-ito}`)** directly for
$m_i = \mathrm{rank}(E_i)$. -/
theorem bannai_ito_rank_unimodal {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ (E i).rank) := by
  have heq : (fun i : Fin (d + 1) ↦ (E i).rank) =
      fun i : Fin (d + 1) ↦ AssociationScheme.multiplicity (E i) :=
    funext fun i ↦ rank_idempotent_eq_multiplicity hE i
  rw [heq]
  exact bannai_ito_multiplicity_unimodal hsym hQ

/-- Intermediate pairwise inequality (line 206): taking $a = j - i$ and $b = c = i$ in
`\label{eq:intro-wm}` yields $m_i \le m_j$ whenever $0 \le i \le j$ and $i + j \le d$. -/
theorem multiplicity_le_of_le_of_add_le {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {i j : ℕ} (hij : i ≤ j) (hijd : i + j ≤ d) :
    AssociationScheme.multiplicity (E ⟨i, by omega⟩) ≤
      AssociationScheme.multiplicity (E ⟨j, by omega⟩) := by
  have h := multiplicity_mul_ge_of_wm hsym hQ (a := j - i) (b := i) (c := i) (by omega)
  have hj_eq : (⟨(j - i) + i, by omega⟩ : Fin (d + 1)) = ⟨j, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [hj_eq] at h
  exact Nat.mul_self_le_mul_self_iff.mp h

private lemma lt_add_one_div_two_iff (d i : ℕ) :
    i < (d + 1) / 2 ↔ 2 * i + 1 ≤ d := by
  omega

/-- **Corollary 1.3: Stanton's conjecture (`\label{cor:stanton}`)** (lines 209–216): for each
$i \in \{0, \dots, \lceil d / 2 \rceil - 1\}$ (i.e. `i < (d + 1) / 2`, equivalently
`2 * i + 1 ≤ d`), both $m_i \le m_{i + 1}$ and $m_i \le m_{d - i}$ hold. -/
theorem stanton_multiplicity_inequalities {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {i : ℕ} (hi : i < (d + 1) / 2) :
    AssociationScheme.multiplicity (E ⟨i, by omega⟩) ≤
        AssociationScheme.multiplicity (E ⟨i + 1, by omega⟩) ∧
      AssociationScheme.multiplicity (E ⟨i, by omega⟩) ≤
        AssociationScheme.multiplicity (E ⟨d - i, by omega⟩) := by
  have hi' := (lt_add_one_div_two_iff d i).mp hi
  exact ⟨multiplicity_le_of_le_of_add_le hsym hQ (by omega) (by omega),
   multiplicity_le_of_le_of_add_le hsym hQ (by omega) (by omega)⟩

/-- Rank formulation of **Corollary 1.3 (`\label{cor:stanton}`)** directly for
$m_i = \mathrm{rank}(E_i)$. -/
theorem stanton_rank_inequalities {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {i : ℕ} (hi : i < (d + 1) / 2) :
    (E ⟨i, by omega⟩).rank ≤ (E ⟨i + 1, by omega⟩).rank ∧
      (E ⟨i, by omega⟩).rank ≤ (E ⟨d - i, by omega⟩).rank := by
  simp_rw [rank_idempotent_eq_multiplicity hE]
  exact stanton_multiplicity_inequalities hsym hQ hi

/-- **Nonexistence criterion for proposed $Q$-polynomial parameter sets** (lines 218–230): in any
symmetric association scheme of class number $d \ge 3$, if $m_2^2 < m_1 m_3$ then $(E_0, \dots,
E_d)$ cannot be a $Q$-polynomial ordering (violating `\label{eq:intro-ssa}` at $a = b = c = 1$). -/
theorem not_isQPolynomial_of_multiplicity_two_sq_lt {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} (hd : 3 ≤ d)
    {E : Fin (d + 1) → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E)
    (hlt : AssociationScheme.multiplicity (E ⟨2, by omega⟩) ^ 2 <
      AssociationScheme.multiplicity (E ⟨1, by omega⟩) *
        AssociationScheme.multiplicity (E ⟨3, by omega⟩)) :
    ¬ hE.IsQPolynomial := fun hQ ↦ by
  have h := multiplicity_mul_ge_of_ssa hsym hQ (a := 1) (b := 1) (c := 1) (by omega)
  have h2 : AssociationScheme.multiplicity (E ⟨1 + 1, by omega⟩) *
      AssociationScheme.multiplicity (E ⟨1 + 1, by omega⟩) =
      AssociationScheme.multiplicity (E ⟨2, by omega⟩) ^ 2 := by
    rw [sq]
  have h13 : AssociationScheme.multiplicity (E ⟨1, by omega⟩) *
      AssociationScheme.multiplicity (E ⟨1 + 1 + 1, by omega⟩) =
      AssociationScheme.multiplicity (E ⟨1, by omega⟩) *
        AssociationScheme.multiplicity (E ⟨3, by omega⟩) := rfl
  omega

end MainResults

/-! ### Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

section ConcreteSchemeWitnesses

/-- Concrete intended-domain instantiation on the $1$-class complete scheme ($d = 1$) on any finite
type with $|X| \ge 2$: all hypotheses of Theorem 1.1, Corollary 1.2, and Corollary 1.3 hold jointly
with $m_0 = 1 \le |X| - 1 = m_1$. -/
theorem completeScheme_main_witness (X : Type*) [Fintype X] [DecidableEq X] [Nontrivial X] :
    IsUnimodalFin (fun i : Fin 2 ↦ (completeSchemeIdempotent X i).rank) ∧
    (completeSchemeIdempotent X 0).rank ≤ (completeSchemeIdempotent X 1).rank := by
  have hsym := isSymmAssociationScheme_completeSchemeAdj X
  have hQ := isQPolynomial_completeSchemeIdempotent X
  refine ⟨bannai_ito_rank_unimodal hsym hQ, ?_⟩
  exact (stanton_rank_inequalities hsym hQ (i := 0) (by decide)).1

/-- Concrete multi-class intended-domain instantiation on the $2$-class Hamming scheme $H(2, 2)$
(`cycleFourSchemeIdempotent`, $d = 2$): all hypotheses of Theorem 1.1, log-concavity, Corollary
1.2, and Corollary 1.3 hold jointly with non-constant multiplicities $(m_0, m_1, m_2) = (1, 2, 1)$
satisfying strict log-concavity $m_0 m_2 < m_1^2$. -/
theorem cycleFourScheme_main_witness :
    IsLogConcaveFin
      (fun i : Fin 3 ↦ AssociationScheme.multiplicity (cycleFourSchemeIdempotent i)) ∧
    IsUnimodalFin (fun i : Fin 3 ↦ (cycleFourSchemeIdempotent i).rank) ∧
    (cycleFourSchemeIdempotent 0).rank ≤ (cycleFourSchemeIdempotent 1).rank ∧
    (cycleFourSchemeIdempotent 0).rank ≤ (cycleFourSchemeIdempotent 2).rank := by
  have hsym := isSymmAssociationScheme_cycleFourSchemeAdj
  have hQ := isQPolynomial_cycleFourSchemeIdempotent
  have hst := stanton_rank_inequalities hsym hQ (i := 0) (by decide)
  exact ⟨isLogConcaveFin_multiplicity hsym hQ, bannai_ito_rank_unimodal hsym hQ, hst.1, hst.2⟩

end ConcreteSchemeWitnesses

end Papers.arxiv_2609_12573
