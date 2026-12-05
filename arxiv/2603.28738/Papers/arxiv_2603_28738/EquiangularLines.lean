module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varun Sivashankar, "Upper bound on the
   $k$-th eigenvalue of a graph", arXiv:2603.28738, https://arxiv.org/abs/2603.28738v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import Papers.arxiv_2603_28738.Defs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Equiangular Lines, Seidel Double Covers, and Tightness Lower Bounds

Formalizes Section 5.1 and Section 1 tightness lower bounds of Varun
Sivashankar, *Upper bound on the $k$-th eigenvalue of a graph* (`arXiv:2603.28738v1`).

## Main declarations
* `gerzon_card_le`, `lemmens_seidel_extremal`: Gerzon's bound and Lemmens–Seidel ETF coherence.
* `seidelDoubleCover`, `adjEigenvalues_seidelDoubleCover_extremal`,
  `adjEigenvalues_seidelDoubleCover_eq_alphaConst`: Seidel double cover and `(r + 1)`-th eigenvalue.
* `cliqueBlowup`, `adjEigenvalues_cliqueBlowup`, `nikiforovSet_bddAbove`,
  `alphaConst_le_nikiforovConst_of_adjEigenvalues_eq`: `K_t` blow-up scaling and `α_k ≤ c_k`.
* `one_div_le_nikiforovConst`, `disjointCliquesFinFour`, `equiangularLinesDimTwo`,
  `equiangularLinesDimThree`: explicit witnesses for `1 / k ≤ c_k` and `k = 2, 3, 4` tightness.

## Source correspondence
* `main.tex`: lines 118, 124, 144, and 553-565

## Formalization Notes
* `main.tex` line 118 (`arXiv:2603.28738v1`): states that the
  balanced complete `k`-partite graph gives `c_k ≥ 1 / k`, whereas complete `k`-partite graphs
  satisfy `λ_k ≤ 0` (`adjEigenvalues_completeBipartiteTwoTwo_one_le_zero`); `1 / k ≤ c_k` holds for
  the complement `k K_t = cliqueBlowup (⊥ : SimpleGraph (Fin k)) t` (`one_div_le_nikiforovConst`).
-/

public section
namespace Papers.arxiv_2603_28738
open scoped Matrix InnerProductSpace

/-! ### 1. Gerzon's Upper Bound and Lemmens–Seidel Extremal Coherence -/

private abbrev UpperIdx (r : ℕ) : Type := {p : Fin r × Fin r // p.1 ≤ p.2}
private lemma two_mul_card_upperIdx (r : ℕ) : 2 * Fintype.card (UpperIdx r) = (r + 1) * r := by
  have hcard : Fintype.card (UpperIdx r) = ∑ a : Fin r, ∑ b : Fin r, if a ≤ b then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter, ← Fintype.sum_prod_type']
  have hswap : (∑ a : Fin r, ∑ b : Fin r, if b ≤ a then 1 else 0) =
      ∑ a : Fin r, ∑ b : Fin r, if a ≤ b then 1 else 0 := Finset.sum_comm
  have hpt (a b : Fin r) :
      (if a ≤ b then 1 else 0) + (if b ≤ a then 1 else 0) = 1 + if a = b then 1 else 0 := by
    rcases lt_trichotomy a b with h | rfl | h <;> simp [*, le_of_lt, ne_of_lt, ne_of_gt, not_le.mpr]
  have hsum : (∑ a : Fin r, ∑ b : Fin r, if a ≤ b then 1 else 0) +
      (∑ a : Fin r, ∑ b : Fin r, if b ≤ a then 1 else 0) = r * r + r := by
    simp_rw [← Finset.sum_add_distrib, hpt]; simp [Finset.sum_add_distrib]; ring
  rw [hcard]; nlinarith
private lemma card_upperIdx (r : ℕ) : Fintype.card (UpperIdx r) = Nat.choose (r + 1) 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, ← two_mul_card_upperIdx,
    Nat.mul_div_right _ two_pos]
private lemma two_mul_choose_add_one_two (r : ℕ) :
    2 * (Nat.choose (r + 1) 2 : ℝ) = (r : ℝ) * ((r : ℝ) + 1) := by
  have h : ((2 * Nat.choose (r + 1) 2 : ℕ) : ℝ) = (((r + 1) * r : ℕ) : ℝ) :=
    mod_cast card_upperIdx r ▸ two_mul_card_upperIdx r
  push_cast at h; linarith
private def symmSubmodule (r : ℕ) : Submodule ℝ (Matrix (Fin r) (Fin r) ℝ) :=
  { carrier := {M | Mᵀ = M}, zero_mem' := Matrix.transpose_zero
    add_mem' := fun hM hS ↦ by change _ᵀ = _ at hM hS ⊢; rw [Matrix.transpose_add, hM, hS]
    smul_mem' := fun _ _ hM ↦ by change _ᵀ = _ at hM ⊢; rw [Matrix.transpose_smul, hM] }
private def symmEquivUpper (r : ℕ) : symmSubmodule r ≃ₗ[ℝ] (UpperIdx r → ℝ) :=
  { toFun := fun M p ↦ M.1 p.1.1 p.1.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    invFun := fun f ↦ ⟨Matrix.of fun a b ↦
      if h : a ≤ b then f ⟨(a, b), h⟩ else f ⟨(b, a), le_of_not_ge h⟩, by
      ext a b; rcases lt_trichotomy a b with h | rfl | h <;> simp [*, le_of_lt, not_le.mpr]⟩
    left_inv := fun M ↦ Subtype.ext <| Matrix.ext fun a b ↦ by
      simp only [Matrix.of_apply]; split_ifs with h; exacts [rfl, congrFun (congrFun M.2 a) b]
    right_inv := fun f ↦ funext fun ⟨⟨_, _⟩, hab⟩ ↦ by simp [hab] }
private noncomputable def rankOneProj {r N : ℕ} (Φ : Matrix (Fin r) (Fin N) ℝ) (j : Fin N) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.vecMulVec (Matrix.frameCol Φ j).ofLp (Matrix.frameCol Φ j).ofLp
private lemma trace_rankOneProj_mul {r N : ℕ} {Φ : Matrix (Fin r) (Fin N) ℝ} {α : ℝ}
    (hΦ : Matrix.IsEquiangular Φ 1 α) (j k : Fin N) :
    (rankOneProj Φ j * rankOneProj Φ k).trace = if j = k then 1 else α ^ 2 := by
  simp only [rankOneProj, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul,
    smul_eq_mul, show (Matrix.frameCol Φ j).ofLp ⬝ᵥ (Matrix.frameCol Φ k).ofLp =
      ⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_ℝ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm], ← sq]
  by_cases hjk : j = k
  · subst hjk; simp [hΦ.norm_frameCol_sq j]
  · simp [hjk, ← sq_abs, ← Real.norm_eq_abs, hΦ.norm_inner_frameCol_of_ne hjk]
private lemma linearIndependent_rankOneProj {r N : ℕ} {Φ : Matrix (Fin r) (Fin N) ℝ} {α : ℝ}
    (hΦ : Matrix.IsEquiangular Φ 1 α) (hα : α < 1) : LinearIndependent ℝ (fun j : Fin N ↦
      (⟨rankOneProj Φ j, Matrix.transpose_vecMulVec _ _⟩ : symmSubmodule r)) := by
  refine LinearIndependent.of_comp (symmSubmodule r).subtype (Fintype.linearIndependent_iff.mpr ?_)
  intro c hc; simp only [Function.comp_def, Submodule.coe_subtype] at hc
  have hzero : ((∑ j : Fin N, c j • rankOneProj Φ j) *
      (∑ k : Fin N, c k • rankOneProj Φ k)).trace = 0 := by
    rw [hc, Matrix.zero_mul, Matrix.trace_zero]
  have hsplit (j k : Fin N) : c j * c k * (if j = k then (1 : ℝ) else α ^ 2) =
      (if j = k then (1 - α ^ 2) * c j ^ 2 else 0) + α ^ 2 * (c j * c k) := by
    by_cases hjk : j = k <;> [subst hjk; skip] <;> simp only [*, ↓reduceIte, zero_add] <;> ring
  have hexp : ((∑ j : Fin N, c j • rankOneProj Φ j) * (∑ k : Fin N, c k • rankOneProj Φ k)).trace =
      (1 - α ^ 2) * (∑ j : Fin N, c j ^ 2) + α ^ 2 * (∑ j : Fin N, c j) ^ 2 := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_rankOneProj_mul hΦ, hsplit,
      Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (by simp [Finset.sum_ite_eq]) ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hexp] at hzero; have hdiff : 0 < 1 - α ^ 2 := by nlinarith [hΦ.coherence_nonneg, hα]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp <|
    le_antisymm (nonpos_of_mul_nonpos_right (by nlinarith [sq_nonneg (α * ∑ j, c j)]) hdiff)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact fun j ↦ sq_eq_zero_iff.mp (h0 j (Finset.mem_univ j))
/-- **Gerzon's upper bound for real equiangular lines**: `N ≤ Nat.choose (r + 1) 2`. -/
theorem gerzon_card_le {r N : ℕ} {Φ : Matrix (Fin r) (Fin N) ℝ} {α : ℝ}
    (hΦ : Matrix.IsEquiangular Φ 1 α) (hα : α < 1) : N ≤ Nat.choose (r + 1) 2 := by
  simpa [Fintype.card_fin, (symmEquivUpper r).finrank_eq, Module.finrank_pi, card_upperIdx] using
    (linearIndependent_rankOneProj hΦ hα).fintype_card_le_finrank
/-- **Lemmens–Seidel extremal theorem**: extremal coherence `α = 1 / √(r + 2)` and `IsETF`. -/
theorem lemmens_seidel_extremal {r N : ℕ} {Φ : Matrix (Fin r) (Fin N) ℝ} {α : ℝ}
    (hr : 2 ≤ r) (hΦ : Matrix.IsEquiangular Φ 1 α) (hα : α < 1) (hN : N = Nat.choose (r + 1) 2) :
    α = 1 / Real.sqrt ((r : ℝ) + 2) ∧ Matrix.IsETF Φ ((N : ℝ) / (r : ℝ)) 1 α := by
  have hN_ge : 3 ≤ N := by simpa [hN] using (Nat.choose_mono 2 (by omega) : Nat.choose 3 2 ≤ _)
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hcard : Fintype.card (Fin N) = Module.finrank ℝ (symmSubmodule r) := by
    rw [Fintype.card_fin, (symmEquivUpper r).finrank_eq, Module.finrank_pi, card_upperIdx, hN]
  let b := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_rankOneProj hΦ hα) hcard
  let c : Fin N → ℝ := fun j ↦ b.repr ⟨1, Matrix.transpose_one⟩ j
  have hM_eq : ∑ j : Fin N, c j • rankOneProj Φ j = (1 : Matrix (Fin r) (Fin r) ℝ) := by
    simpa [b, c] using congrArg Subtype.val (b.sum_repr ⟨1, Matrix.transpose_one⟩)
  have htr_proj (j : Fin N) : (rankOneProj Φ j).trace = 1 := by
    have hnorm := hΦ.norm_frameCol_sq j; rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [Matrix.trace, Matrix.diag_apply, rankOneProj, Matrix.vecMulVec_apply, Real.norm_eq_abs,
      sq_abs, sq] using hnorm
  have hci_eq (i : Fin N) : (1 - α ^ 2) * c i + α ^ 2 * (∑ j : Fin N, c j) = 1 := by
    have hdot := congrArg (fun M ↦ (M * rankOneProj Φ i).trace) hM_eq
    rw [Matrix.one_mul, htr_proj i, Finset.sum_mul] at hdot
    have hsplit (j : Fin N) : c j * (if j = i then (1 : ℝ) else α ^ 2) =
        (if j = i then (1 - α ^ 2) * c i else 0) + α ^ 2 * c j := by
      by_cases hji : j = i <;> [subst hji; skip] <;> simp only [*, ↓reduceIte, zero_add] <;> ring
    simp_rw [Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      trace_rankOneProj_mul hΦ, hsplit, Finset.sum_add_distrib, ← Finset.mul_sum] at hdot
    simpa [Finset.sum_ite_eq'] using hdot
  have htr_sum : ∑ j : Fin N, c j = (r : ℝ) := by
    simpa [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_one, htr_proj] using
      congrArg Matrix.trace hM_eq
  have ⟨hN_pos, hr_pos⟩ : (0 : ℝ) < N ∧ (0 : ℝ) < r := ⟨by positivity, by positivity⟩
  have hdiff : 0 < 1 - α ^ 2 := by nlinarith [hΦ.coherence_nonneg, hα]
  have hsum_tot : (1 - α ^ 2) * r + N * (α ^ 2 * r) = (N : ℝ) := by
    rw [← htr_sum]; simpa [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_fin] using
      Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = _) fun i _ ↦ hci_eq i
  have hci_const (i : Fin N) : c i = r / N := by
    have hmul : (1 - α ^ 2) * (N * c i - r) = 0 := by nlinarith [htr_sum ▸ hci_eq i]
    exact eq_div_of_mul_eq hN_pos.ne' (by linarith [(mul_eq_zero.mp hmul).resolve_left hdiff.ne'])
  have htight_eq : Φ * Φᵀ = ((N : ℝ) / r) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have hframe_sum : ∑ j : Fin N, rankOneProj Φ j = Φ * Φᵀ := by
      ext a d; simp [rankOneProj, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]
    have h1 : ((r : ℝ) / N) • (Φ * Φᵀ) = 1 := by
      rw [← hframe_sum, Finset.smul_sum]; simpa [hci_const] using hM_eq
    rw [← h1, smul_smul, div_mul_div_cancel₀ hr_pos.ne', div_self hN_pos.ne', one_smul]
  have h2N : 2 * (N : ℝ) = r * (r + 1) := by simpa [hN] using two_mul_choose_add_one_two r
  have hr1 : (0 : ℝ) < r - 1 := by linarith [show (2 : ℝ) ≤ r by exact_mod_cast hr]
  have hrel : ((r : ℝ) - 1) * r * (α ^ 2 * (r + 2) - 1) = 0 := by
    linear_combination 2 * hsum_tot + (1 - α ^ 2 * r) * h2N
  have hsq_eq : α ^ 2 = (1 / Real.sqrt (r + 2)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]; exact eq_div_of_mul_eq (by positivity)
      (by linarith [(mul_eq_zero.mp hrel).resolve_left (mul_pos hr1 hr_pos).ne'])
  exact ⟨(sq_eq_sq₀ hΦ.coherence_nonneg (by positivity)).mp hsq_eq, Matrix.isETF_iff.mpr
    ⟨Matrix.isTightFrameMatrix_iff.mpr ⟨div_pos hN_pos hr_pos, by simpa using htight_eq⟩, hΦ⟩⟩

/-! ### 2. Seidel Double-Cover Graph and Exact `(r + 1)`-th Eigenvalue -/

private lemma eigenvalues₀_eq_of_subspaces {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (idx : Fin (Fintype.card ι)) (μ : ℝ)
    (hlow : ∃ U : Submodule ℝ (EuclideanSpace ℝ ι), (idx : ℕ) + 1 ≤ Module.finrank ℝ U ∧
      ∀ x ∈ U, μ * ‖x‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin A x, x⟫_ℝ)
    (hupp : ∃ W : Submodule ℝ (EuclideanSpace ℝ ι),
      Fintype.card ι - (idx : ℕ) ≤ Module.finrank ℝ W ∧
      ∀ x ∈ W, ⟪Matrix.toEuclideanLin A x, x⟫_ℝ ≤ μ * ‖x‖ ^ 2) : hA.eigenvalues₀ idx = μ := by
  let hTsym : (Matrix.toEuclideanLin A).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let hn := finrank_euclideanSpace (𝕜 := ℝ) (ι := ι)
  change hTsym.eigenvalues hn idx = μ; refine le_antisymm ?_ ?_
  · obtain ⟨W, hWdim, hWupp⟩ := hupp
    obtain ⟨V, hVdim, hVlow⟩ := hTsym.exists_submodule_forall_unit_eigenvalue_le_re_inner hn idx
    have hinf : V ⊓ W ≠ ⊥ := Submodule.inf_ne_bot_of_finrank_lt
      (by have := idx.isLt; rw [hn, hVdim]; omega)
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
    obtain ⟨hzV, hzW⟩ := Submodule.mem_inf.mp hz; have hx1 : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
    have h1 := hVlow (‖z‖⁻¹ • z) (V.smul_mem _ hzV) hx1
    have h2 := hWupp (‖z‖⁻¹ • z) (W.smul_mem _ hzW)
    rw [RCLike.re_to_real] at h1; rw [hx1, one_pow, mul_one] at h2; exact h1.trans h2
  · obtain ⟨U, hUdim, hUlow⟩ := hlow; obtain ⟨x, hxU, hx1, hxle⟩ :=
      hTsym.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank hn idx U hUdim
    have h1 := hUlow x hxU; rw [hx1, one_pow, mul_one] at h1; rw [RCLike.re_to_real] at hxle
    exact h1.trans hxle
/-- Seidel's `2N`-vertex switching double-cover graph on `Fin N × Bool` for columns of `Φ`. -/
def seidelDoubleCover {r N : ℕ} (Φ : Matrix (Fin r) (Fin N) ℝ) : SimpleGraph (Fin N × Bool) where
  Adj u v := u.1 ≠ v.1 ∧ ((0 < ⟪Matrix.frameCol Φ u.1, Matrix.frameCol Φ v.1⟫_ℝ ∧ u.2 = v.2) ∨
    (⟪Matrix.frameCol Φ u.1, Matrix.frameCol Φ v.1⟫_ℝ < 0 ∧ u.2 ≠ v.2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rw [real_inner_comm]; exact h.2.imp (fun ⟨p, b⟩ ↦ ⟨p, b.symm⟩) (fun ⟨n, b⟩ ↦ ⟨n, b.symm⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
@[simp, grind =] theorem seidelDoubleCover_adj {r N : ℕ} (Φ : Matrix (Fin r) (Fin N) ℝ)
    (u v : Fin N × Bool) : (seidelDoubleCover Φ).Adj u v ↔ u.1 ≠ v.1 ∧
      ((0 < ⟪Matrix.frameCol Φ u.1, Matrix.frameCol Φ v.1⟫_ℝ ∧ u.2 = v.2) ∨
        (⟪Matrix.frameCol Φ u.1, Matrix.frameCol Φ v.1⟫_ℝ < 0 ∧ u.2 ≠ v.2)) := by rfl

/-- Classical decidability of adjacency in `seidelDoubleCover Φ`. -/
noncomputable instance instDecidableRelSeidelDoubleCoverAdj {r N : ℕ}
    (Φ : Matrix (Fin r) (Fin N) ℝ) : DecidableRel (seidelDoubleCover Φ).Adj :=
  fun _ _ ↦ Classical.propDecidable _
private def seidelSign (b : Bool) : ℝ := if b then 1 else -1
private noncomputable def seidelSym {N : ℕ} (x : EuclideanSpace ℝ (Fin N × Bool)) (i : Fin N) :
    ℝ := (x.ofLp (i, true) + x.ofLp (i, false)) / 2
private noncomputable def seidelAnti {N : ℕ} (x : EuclideanSpace ℝ (Fin N × Bool)) (i : Fin N) :
    ℝ := (x.ofLp (i, true) - x.ofLp (i, false)) / 2
private lemma adjMatrix_seidelDoubleCover_of_ne {r N : ℕ} {Φ : Matrix (Fin r) (Fin N) ℝ}
    [DecidableRel (seidelDoubleCover Φ).Adj] {α : ℝ} (hΦ : Matrix.IsEquiangular Φ 1 α)
    (hα_pos : 0 < α) {i j : Fin N} (hij : i ≠ j) (b₁ b₂ : Bool) :
    (seidelDoubleCover Φ).adjMatrix ℝ (i, b₁) (j, b₂) =
      (1 + seidelSign b₁ * seidelSign b₂ * ((Φᵀ * Φ) i j / α)) / 2 := by
  have hnorm := hΦ.norm_inner_frameCol_of_ne hij
  have hinner : ⟪Matrix.frameCol Φ i, Matrix.frameCol Φ j⟫_ℝ = (Φᵀ * Φ) i j := by
    simpa using Matrix.inner_frameCol_eq_conjTranspose_mul Φ i j
  rw [Real.norm_eq_abs, hinner] at hnorm; rcases (abs_eq hα_pos.le).mp hnorm with hpos | hneg
  · cases b₁ <;> cases b₂ <;> simp [SimpleGraph.adjMatrix_apply, hij, hinner, hpos, hα_pos,
      not_lt_of_gt hα_pos, div_self hα_pos.ne', seidelSign]
  · have hn : -α < 0 := neg_lt_zero.mpr hα_pos
    cases b₁ <;> cases b₂ <;> simp [SimpleGraph.adjMatrix_apply, hij, hinner, hneg, hn,
      not_lt_of_gt hn, neg_div, div_self hα_pos.ne', seidelSign]
private lemma quadForm_seidelDoubleCover {r N : ℕ} {Φ : Matrix (Fin r) (Fin N) ℝ}
    [DecidableRel (seidelDoubleCover Φ).Adj] {α : ℝ} (hΦ : Matrix.IsEquiangular Φ 1 α)
    (hα_pos : 0 < α) (x : EuclideanSpace ℝ (Fin N × Bool)) :
    ‖x‖ ^ 2 = 2 * (∑ i : Fin N, seidelSym x i ^ 2) + 2 * (∑ i : Fin N, seidelAnti x i ^ 2) ∧
      ⟪Matrix.toEuclideanLin ((seidelDoubleCover Φ).adjMatrix ℝ) x, x⟫_ℝ =
        2 * (∑ i : Fin N, seidelSym x i) ^ 2 - 2 * (∑ i : Fin N, seidelSym x i ^ 2) +
          (2 / α) * (∑ a : Fin r, ((Φ *ᵥ seidelAnti x) a) ^ 2) -
            (2 / α) * (∑ i : Fin N, seidelAnti x i ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type (f := fun q ↦ ‖x.ofLp q‖ ^ 2)]
    simp only [Fintype.sum_bool, Real.norm_eq_abs, sq_abs, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [seidelSym, seidelAnti]; ring
  · let A := (seidelDoubleCover Φ).adjMatrix ℝ
    have hquad_raw : ⟪Matrix.toEuclideanLin A x, x⟫_ℝ = ∑ i : Fin N, ∑ j : Fin N,
        ∑ b₁ : Bool, ∑ b₂ : Bool, x.ofLp (i, b₁) * A (i, b₁) (j, b₂) * x.ofLp (j, b₂) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]; exact Finset.sum_congr rfl
        fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiag (i : Fin N) : (Φᵀ * Φ) i i = 1 := by
      rw [show (Φᵀ * Φ) i i = ⟪Matrix.frameCol Φ i, Matrix.frameCol Φ i⟫_ℝ by
        simpa using (Matrix.inner_frameCol_eq_conjTranspose_mul Φ i i).symm,
        real_inner_self_eq_norm_sq, hΦ.norm_frameCol_sq i]
    have hpair (i j : Fin N) : (∑ b₁ : Bool, ∑ b₂ : Bool,
        x.ofLp (i, b₁) * A (i, b₁) (j, b₂) * x.ofLp (j, b₂)) = (2 * seidelSym x i * seidelSym x j -
          if i = j then 2 * seidelSym x i ^ 2 else 0) + ((2 / α) * ((Φᵀ * Φ) i j) *
            seidelAnti x i * seidelAnti x j -
            if i = j then (2 / α) * seidelAnti x i ^ 2 else 0) := by
      by_cases hij : i = j
      · subst hij; have hA0 (b₁ b₂) : A (i, b₁) (i, b₂) = 0 := by
          simp [A, SimpleGraph.adjMatrix_apply]
        simp only [hA0, mul_zero, zero_mul, Finset.sum_const_zero, ↓reduceIte, hdiag i]; ring
      · simp_rw [show ∀ b₁ b₂, A (i, b₁) (j, b₂) = (1 + seidelSign b₁ * seidelSign b₂ *
          ((Φᵀ * Φ) i j / α)) / 2 from adjMatrix_seidelDoubleCover_of_ne hΦ hα_pos hij]
        simp only [hij, ↓reduceIte, Fintype.sum_bool, seidelSign, seidelSym, seidelAnti,
          Bool.false_eq_true]; field_simp [hα_pos.ne']; ring
    have hu_all : ∑ i : Fin N, ∑ j : Fin N, 2 * seidelSym x i * seidelSym x j =
        2 * (∑ i : Fin N, seidelSym x i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hv_all : ∑ i : Fin N, ∑ j : Fin N, (2 / α) * ((Φᵀ * Φ) i j) * seidelAnti x i *
        seidelAnti x j = (2 / α) * ∑ a : Fin r, ((Φ *ᵥ seidelAnti x) a) ^ 2 := by
      have hgram : ∑ a : Fin r, ((Φ *ᵥ seidelAnti x) a) ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N, ((Φᵀ * Φ) i j) * seidelAnti x i * seidelAnti x j := by
        simp only [Matrix.mulVec, dotProduct, sq, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hgram, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hquad_raw]; simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hu_all, hv_all]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]; ring
private lemma sum_mulVec_transpose_sq_of_tight {r N : ℕ} {Φ : Matrix (Fin r) (Fin N) ℝ} {c : ℝ}
    (htight : Φ * Φᵀ = c • (1 : Matrix (Fin r) (Fin r) ℝ)) (z : Fin r → ℝ) :
    ∑ i : Fin N, (Φᵀ *ᵥ z) i ^ 2 = c * ∑ a : Fin r, z a ^ 2 := by
  simpa only [dotProduct, sq] using (show (Φᵀ *ᵥ z) ⬝ᵥ (Φᵀ *ᵥ z) = c * (z ⬝ᵥ z) by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, htight,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul])
private lemma sum_mulVec_sq_le_of_tight {r N : ℕ} {Φ : Matrix (Fin r) (Fin N) ℝ} (hr : 1 ≤ r)
    (hN : 1 ≤ N) (htight : Φ * Φᵀ = ((N : ℝ) / r) • (1 : Matrix (Fin r) (Fin r) ℝ))
    (v : Fin N → ℝ) : ∑ a : Fin r, ((Φ *ᵥ v) a) ^ 2 ≤ ((N : ℝ) / r) * ∑ i : Fin N, v i ^ 2 := by
  have ⟨hr_pos, hN_pos⟩ : (0 : ℝ) < r ∧ (0 : ℝ) < N := ⟨by positivity, by positivity⟩
  let y : Fin r → ℝ := Φ *ᵥ v; let w : Fin N → ℝ := v - ((r : ℝ) / N) • (Φᵀ *ᵥ y)
  have hw : 0 ≤ (v ⬝ᵥ v) - ((r : ℝ) / N) * (y ⬝ᵥ y) := by
    have hyy : (Φᵀ *ᵥ y) ⬝ᵥ (Φᵀ *ᵥ y) = ((N : ℝ) / r) * (y ⬝ᵥ y) := by
      simpa only [dotProduct, sq] using sum_mulVec_transpose_sq_of_tight htight y
    have hexp : w ⬝ᵥ w = (v ⬝ᵥ v) - ((r : ℝ) / N) * (y ⬝ᵥ y) := by
      simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm (Φᵀ *ᵥ y) v, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hyy]
      field_simp [hr_pos.ne', hN_pos.ne']; ring
    exact hexp ▸ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hmul := mul_nonneg (div_pos hN_pos hr_pos).le hw
  have hc : ((N : ℝ) / r) * (((r : ℝ) / N) * (y ⬝ᵥ y)) = y ⬝ᵥ y := by
    field_simp [hr_pos.ne', hN_pos.ne']
  simp only [y, dotProduct, ← sq] at hmul hc; linarith
/-- **Exact `(r + 1)`-th eigenvalue of the extremal Seidel double cover**: `(N - r) / (α * r)`. -/
theorem adjEigenvalues_seidelDoubleCover_extremal {r N : ℕ} {Φ : Matrix (Fin r) (Fin N) ℝ}
    [DecidableRel (seidelDoubleCover Φ).Adj] {α : ℝ} (hr : 2 ≤ r) (hΦ : Matrix.IsEquiangular Φ 1 α)
    (hα : α < 1) (hN : N = Nat.choose (r + 1) 2) (hr_lt : r < Fintype.card (Fin N × Bool)) :
    (seidelDoubleCover Φ).adjEigenvalues ⟨r, hr_lt⟩ = ((N : ℝ) - (r : ℝ)) / (α * (r : ℝ)) := by
  obtain ⟨hα_eq, hETF⟩ := lemmens_seidel_extremal hr hΦ hα hN
  have htight : Φ * Φᵀ = ((N : ℝ) / r) • (1 : Matrix (Fin r) (Fin r) ℝ) := by simpa using hETF.1.2
  have ⟨hs_pos, hr_pos, hr2⟩ : 0 < sParam r ∧ (0 : ℝ) < r ∧ (2 : ℝ) ≤ r :=
    ⟨sParam_pos r, by positivity, mod_cast hr⟩
  have hN_ge : 3 ≤ N := by simpa [hN] using (Nat.choose_mono 2 (by omega) : Nat.choose 3 2 ≤ _)
  have ⟨hα_pos, hN_pos⟩ : 0 < α ∧ (0 : ℝ) < N :=
    ⟨by rw [hα_eq, ← sParam_def]; positivity, by positivity⟩
  have h2N : 2 * (N : ℝ) = r * (r + 1) := by simpa [hN] using two_mul_choose_add_one_two r
  let μ : ℝ := ((N : ℝ) - r) / (α * r)
  have hμ_nonneg : 0 ≤ μ := div_nonneg (by nlinarith) (by positivity)
  have hμ_le_N1 : μ ≤ (N : ℝ) - 1 := by
    have hμ_val : μ = ((r : ℝ) - 1) * sParam r / 2 := by
      dsimp [μ]; rw [hα_eq, ← sParam_def]; field_simp [hs_pos.ne', hr_pos.ne']; nlinarith
    have hN1_val : (N : ℝ) - 1 = ((r : ℝ) - 1) * sParam r ^ 2 / 2 := by rw [sParam_sq]; nlinarith
    rw [hμ_val, hN1_val]; nlinarith [two_le_sParam hr]
  have hμ_ident (S : ℝ) : (2 / α) * (((N : ℝ) / r) * S) - (2 / α) * S = μ * (2 * S) := by
    dsimp [μ]; field_simp [hα_pos.ne', hr_pos.ne']
  rw [SimpleGraph.adjEigenvalues_def]; refine eigenvalues₀_eq_of_subspaces
    (seidelDoubleCover Φ).isHermitian_adjMatrix_real ⟨r, hr_lt⟩ μ ?_ ?_
  · let liftMap : (ℝ × (Fin r → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Bool) :=
      { toFun := fun p ↦ WithLp.toLp 2 fun q ↦ p.1 + seidelSign q.2 * (Φᵀ *ᵥ p.2) q.1
        map_add' := fun _ _ ↦ by ext q; simp [Matrix.mulVec_add]; ring
        map_smul' := fun _ _ ↦ by ext q; simp [Matrix.mulVec_smul]; ring }
    have hinj : Function.Injective liftMap := fun p₁ p₂ hp ↦ by
      have htrue (i : Fin N) : p₁.1 + (Φᵀ *ᵥ p₁.2) i = p₂.1 + (Φᵀ *ᵥ p₂.2) i := by
        simpa [liftMap, seidelSign] using congrFun (congrArg WithLp.ofLp hp) (i, true)
      have hfalse (i : Fin N) : p₁.1 + -(Φᵀ *ᵥ p₁.2) i = p₂.1 + -(Φᵀ *ᵥ p₂.2) i := by
        simpa [liftMap, seidelSign] using congrFun (congrArg WithLp.ofLp hp) (i, false)
      have hv0 : Φᵀ *ᵥ (p₁.2 - p₂.2) = 0 := funext fun i ↦ by
        simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply]; linarith [htrue i, hfalse i]
      have hmul := congrArg (Φ *ᵥ ·) hv0; rw [Matrix.mulVec_mulVec, htight, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact Prod.ext (by linarith [htrue ⟨0, by omega⟩, hfalse ⟨0, by omega⟩])
        (sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_left (div_pos hN_pos hr_pos).ne'))
    refine ⟨LinearMap.range liftMap, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self,
        Module.finrank_pi, Fintype.card_fin]; change r + 1 ≤ 1 + r; omega
    · rintro x ⟨⟨c, z⟩, rfl⟩
      obtain ⟨hnorm, hquad⟩ := quadForm_seidelDoubleCover hΦ hα_pos (liftMap (c, z))
      have hu (i : Fin N) : seidelSym (liftMap (c, z)) i = c := by
        simp only [seidelSym, liftMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
          seidelSign, ↓reduceIte, Bool.false_eq_true]; ring
      have hv_eq : seidelAnti (liftMap (c, z)) = Φᵀ *ᵥ z := funext fun i ↦ by
        simp only [seidelAnti, liftMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
          seidelSign, ↓reduceIte, Bool.false_eq_true]; ring
      have hΦv_sq : ∑ a : Fin r, ((Φ *ᵥ seidelAnti (liftMap (c, z))) a) ^ 2 =
          ((N : ℝ) / r) * ∑ i : Fin N, seidelAnti (liftMap (c, z)) i ^ 2 := by
        rw [hv_eq, Matrix.mulVec_mulVec, htight, Matrix.smul_mulVec, Matrix.one_mulVec,
          sum_mulVec_transpose_sq_of_tight htight z]
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
      have hu_sum : (∑ i : Fin N, seidelSym (liftMap (c, z)) i) ^ 2 =
          N * ∑ i : Fin N, seidelSym (liftMap (c, z)) i ^ 2 := by
        simp only [hu, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sq]; ring
      rw [hnorm, hquad, hu_sum, hΦv_sq]; nlinarith [hμ_le_N1,
        hμ_ident (∑ i : Fin N, seidelAnti (liftMap (c, z)) i ^ 2),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (seidelSym (liftMap (c, z)) i)]
  · let sumSymLM : EuclideanSpace ℝ (Fin N × Bool) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ i : Fin N, (x.ofLp (i, true) + x.ofLp (i, false))
        map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib, add_add_add_comm]
        map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_add] }
    refine ⟨LinearMap.ker sumSymLM, ?_, fun x hx ↦ ?_⟩
    · have hrnk := LinearMap.finrank_range_add_finrank_ker sumSymLM
      have hrng : Module.finrank ℝ (LinearMap.range sumSymLM) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range sumSymLM)
      rw [finrank_euclideanSpace] at hrnk
      change Fintype.card (Fin N × Bool) - r ≤ Module.finrank ℝ (LinearMap.ker sumSymLM); omega
    · obtain ⟨hnorm, hquad⟩ := quadForm_seidelDoubleCover hΦ hα_pos x
      have hx0 : ∑ i : Fin N, (x.ofLp (i, true) + x.ofLp (i, false)) = 0 := hx
      have hu0 : ∑ i : Fin N, seidelSym x i = 0 := by
        dsimp [seidelSym]; rw [← Finset.sum_div, hx0, zero_div]
      have hv_bound := mul_le_mul_of_nonneg_left
        (sum_mulVec_sq_le_of_tight (by omega) (by omega) htight (seidelAnti x))
        (show 0 ≤ 2 / α by positivity)
      rw [hnorm, hquad, hu0]; nlinarith [hμ_nonneg, hμ_ident (∑ i : Fin N, seidelAnti x i ^ 2),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (seidelSym x i)]
/-- **Tightness on the extremal Seidel double cover**: `λ_{r+1} = α_{r+1} |V| - 1`. -/
theorem adjEigenvalues_seidelDoubleCover_eq_alphaConst {r N : ℕ} {Φ : Matrix (Fin r) (Fin N) ℝ}
    [DecidableRel (seidelDoubleCover Φ).Adj] {α : ℝ} (hr : 2 ≤ r) (hΦ : Matrix.IsEquiangular Φ 1 α)
    (hα : α < 1) (hN : N = Nat.choose (r + 1) 2) (hr_lt : r < Fintype.card (Fin N × Bool)) :
    (seidelDoubleCover Φ).adjEigenvalues ⟨r, hr_lt⟩ =
      alphaConst (r + 1) * (Fintype.card (Fin N × Bool) : ℝ) - 1 := by
  rw [adjEigenvalues_seidelDoubleCover_extremal hr hΦ hα hN hr_lt]
  obtain ⟨hα_eq, _⟩ := lemmens_seidel_extremal hr hΦ hα hN
  have hcard : (Fintype.card (Fin N × Bool) : ℝ) = 2 * N := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hN_val : (N : ℝ) = r * (r + 1) / 2 := by
    linarith [show 2 * (N : ℝ) = r * (r + 1) by simpa [hN] using two_mul_choose_add_one_two r]
  rw [hα_eq, alphaConst_def, hcard, hN_val]; push_cast; rw [show (r : ℝ) + 1 + 1 = r + 2 by ring]
  have hs_pos : 0 < Real.sqrt (r + 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hs_pos.ne', (show (0 : ℝ) < r by positivity).ne',
    (show (0 : ℝ) < r + 1 by positivity).ne']; ring

/-! ### 3. Balanced Clique Blow-Up and Lower Bounds on `nikiforovConst` -/

/-- The balanced `t`-clique blow-up `G[K_t]` on `V × Fin t`. -/
def cliqueBlowup {V : Type*} (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V × Fin t) :=
  { Adj := fun x y ↦ (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ G.Adj x.1 y.1
    symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩) fun hadj ↦ G.adj_symm hadj⟩
    loopless := ⟨fun x h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) (G.loopless.irrefl x.1)⟩ }
@[simp, grind =] theorem cliqueBlowup_adj {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (x y : V × Fin t) :
    (cliqueBlowup G t).Adj x y ↔ (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ G.Adj x.1 y.1 := by rfl
/-- Computable decidability of adjacency in `cliqueBlowup G t`. -/
instance instDecidableRelCliqueBlowupAdj {V : Type*} {G : SimpleGraph V} {t : ℕ}
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (cliqueBlowup G t).Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ G.Adj x.1 y.1))
private noncomputable def fiberSumLM {V : Type*} (t : ℕ) :
    EuclideanSpace ℝ (V × Fin t) →ₗ[ℝ] EuclideanSpace ℝ V :=
  { toFun := fun x ↦ WithLp.toLp 2 fun u ↦ ∑ a : Fin t, x.ofLp (u, a)
    map_add' := fun _ _ ↦ by ext u; simp [Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by ext u; simp [Finset.mul_sum] }
private noncomputable def fiberLiftLM {V : Type*} (t : ℕ) :
    EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ (V × Fin t) :=
  { toFun := fun y ↦ WithLp.toLp 2 fun q ↦ y.ofLp q.1
    map_add' := fun _ _ ↦ by ext q; simp, map_smul' := fun _ _ ↦ by ext q; simp }
private lemma quadForm_add_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ ι) : ⟪Matrix.toEuclideanLin M z, z⟫_ℝ + ‖z‖ ^ 2 =
      ∑ p : ι, ∑ q : ι, (M p q + if p = q then (1 : ℝ) else 0) * z.ofLp p * z.ofLp q := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    EuclideanSpace.norm_sq_eq, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Real.norm_eq_abs, sq_abs]
  rw [show z.ofLp p ^ 2 = ∑ q : ι, (if p = q then (1 : ℝ) else 0) * z.ofLp p * z.ofLp q by
    simp [Finset.sum_ite_eq, sq], ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma quadForm_cliqueBlowup_add_norm_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (x : EuclideanSpace ℝ (V × Fin t)) :
    ⟪Matrix.toEuclideanLin ((cliqueBlowup G t).adjMatrix ℝ) x, x⟫_ℝ + ‖x‖ ^ 2 =
      ⟪Matrix.toEuclideanLin (G.adjMatrix ℝ) (fiberSumLM t x), fiberSumLM t x⟫_ℝ +
        ‖fiberSumLM t x‖ ^ 2 := by
  have hent (u v : V) (a b : Fin t) :
      (cliqueBlowup G t).adjMatrix ℝ (u, a) (v, b) + (if (u, a) = (v, b) then (1 : ℝ) else 0) =
        G.adjMatrix ℝ u v + (if u = v then (1 : ℝ) else 0) := by
    by_cases huv : u = v
    · subst huv; by_cases hab : a = b <;> simp [SimpleGraph.adjMatrix_apply, hab]
    · simp [SimpleGraph.adjMatrix_apply, huv]
  rw [quadForm_add_norm_sq, quadForm_add_norm_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; simp_rw [Fintype.sum_prod_type, hent]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [fiberSumLM, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Finset.sum_mul,
    Finset.mul_sum]; rw [Finset.sum_comm]
/-- **Eigenvalue scaling under balanced clique blow-up**: `λ_k(G[K_t]) = t * (λ_k(G) + 1) - 1`. -/
theorem adjEigenvalues_cliqueBlowup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k t : ℕ} (hk : 1 ≤ k) (hn : k ≤ Fintype.card V)
    (ht : 1 ≤ t) (hnonneg : 0 ≤ G.adjEigenvalues ⟨k - 1, by omega⟩ + 1) :
    (cliqueBlowup G t).adjEigenvalues
        ⟨k - 1, by rw [Fintype.card_prod, Fintype.card_fin]; have := Nat.mul_le_mul hn ht; omega⟩ =
      (t : ℝ) * (G.adjEigenvalues ⟨k - 1, by omega⟩ + 1) - 1 := by
  let idxG : Fin (Fintype.card V) := ⟨k - 1, by omega⟩
  let idxH : Fin (Fintype.card (V × Fin t)) :=
    ⟨k - 1, by rw [Fintype.card_prod, Fintype.card_fin]; have := Nat.mul_le_mul hn ht; omega⟩
  let lam := G.adjEigenvalues idxG; let μ := (t : ℝ) * (lam + 1) - 1
  let hTG : (Matrix.toEuclideanLin (G.adjMatrix ℝ)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  let hnG := finrank_euclideanSpace (𝕜 := ℝ) (ι := V)
  have hlam_eq : hTG.eigenvalues hnG idxG = lam := (congrFun G.adjEigenvalues_def idxG).symm
  let bG := hTG.eigenvectorBasis hnG; rw [SimpleGraph.adjEigenvalues_def]
  refine eigenvalues₀_eq_of_subspaces (cliqueBlowup G t).isHermitian_adjMatrix_real idxH μ ?_ ?_
  · let V₀ := bG.spanIndices ↑(Finset.Iic idxG)
    have hinj : Function.Injective ((fiberLiftLM (V := V) t).comp V₀.subtype) := fun _ _ hy ↦
      Subtype.ext (by
        ext u; simpa [fiberLiftLM] using congrFun (congrArg WithLp.ofLp hy) (u, ⟨0, by omega⟩))
    refine ⟨LinearMap.range ((fiberLiftLM t).comp V₀.subtype),
      by rw [LinearMap.finrank_range_of_inj hinj, bG.finrank_spanIndices, Fin.card_Iic], ?_⟩
    rintro x ⟨⟨y, hyV₀⟩, rfl⟩; change μ * ‖fiberLiftLM t y‖ ^ 2 ≤ _
    have hy_quad : lam * ‖y‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin (G.adjMatrix ℝ) y, y⟫_ℝ := by
      simpa using hTG.le_re_inner_apply_self_of_mem_spanIndices hnG
        (fun _ hij ↦ hlam_eq.symm.trans_le (hTG.eigenvalues_antitone hnG (by simpa using hij))) hyV₀
    have hlift_norm : ‖fiberLiftLM t y‖ ^ 2 = t * ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type (f := fun q : V × Fin t ↦ ‖(fiberLiftLM t y).ofLp q‖ ^ 2)]
      simp [fiberLiftLM, Finset.mul_sum]
    have hsum_lift : fiberSumLM t (fiberLiftLM t y) = (t : ℝ) • y := by
      ext u; simp [fiberSumLM, fiberLiftLM]
    have hId := quadForm_cliqueBlowup_add_norm_sq G t (fiberLiftLM t y)
    rw [hsum_lift, map_smul, inner_smul_left, inner_smul_right, conj_trivial, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg t), mul_pow, hlift_norm] at hId
    rw [hlift_norm]; dsimp [μ]; nlinarith
  · let W₀ := bG.spanIndices ↑(Finset.Ici idxG)
    have hW₀dim : Module.finrank ℝ W₀ = Fintype.card V - (k - 1) := by
      rw [bG.finrank_spanIndices, Fin.card_Ici]
    let qMap := W₀.mkQ.comp (fiberSumLM (V := V) t); refine ⟨LinearMap.ker qMap, ?_, fun x hx ↦ ?_⟩
    · have hqdim := Submodule.finrank_quotient_add_finrank W₀; rw [hnG] at hqdim
      have hrng := Submodule.finrank_le (LinearMap.range qMap)
      have hrnk := LinearMap.finrank_range_add_finrank_ker qMap
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin] at hrnk
      change Fintype.card (V × Fin t) - (k - 1) ≤ Module.finrank ℝ (LinearMap.ker qMap)
      rw [Fintype.card_prod, Fintype.card_fin]; omega
    · have hxW₀ : fiberSumLM t x ∈ W₀ := by simpa [qMap] using hx
      have hz_upp : ⟪Matrix.toEuclideanLin (G.adjMatrix ℝ) (fiberSumLM t x), fiberSumLM t x⟫_ℝ ≤
          lam * ‖fiberSumLM t x‖ ^ 2 := by
        simpa using hTG.re_inner_apply_self_le_of_mem_spanIndices hnG
          (fun _ hij ↦ (hTG.eigenvalues_antitone hnG (by simpa using hij)).trans_eq hlam_eq) hxW₀
      have hcs : ‖fiberSumLM t x‖ ^ 2 ≤ t * ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fintype.sum_prod_type (f := fun q : V × Fin t ↦ ‖x.ofLp q‖ ^ 2), Finset.mul_sum]
        exact Finset.sum_le_sum fun u _ ↦ by
          simpa [fiberSumLM, Real.norm_eq_abs, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq
            (Finset.univ : Finset (Fin t)) (fun _ ↦ (1 : ℝ)) (fun a ↦ x.ofLp (u, a))
      dsimp [μ]
      linarith [quadForm_cliqueBlowup_add_norm_sq G t x, mul_le_mul_of_nonneg_left hcs hnonneg]
/-- For every `k : ℕ`, `nikiforovSet k` is bounded above (by `1`). -/
theorem nikiforovSet_bddAbove (k : ℕ) : BddAbove (nikiforovSet k) := by
  classical
  refine ⟨1, fun x hx ↦ ?_⟩; rw [nikiforovSet_def] at hx; rcases hx with ⟨n, hn, _, G, rfl⟩
  rw [Subsingleton.elim (Classical.decRel G.Adj) (inferInstance : DecidableRel G.Adj)]
  have hent (i j : Fin n) : ‖G.adjMatrix ℝ i j‖ ≤ 1 := by
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have habs := G.isHermitian_adjMatrix_real.abs_eigenvalues₀_le_of_entry_le hent
    ⟨k - 1, by rw [Fintype.card_fin]; omega⟩
  rw [show (Fintype.card (Fin n) : ℝ) * 1 = n by simp] at habs; rw [SimpleGraph.adjEigenvalues_def]
  exact (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (abs_le.mp habs).2
/-- Asymptotic clique blow-up lower bound `(λ_k(G) + 1) / |V| ≤ nikiforovConst k`. -/
theorem div_le_nikiforovConst_of_adjEigenvalues_add_one_nonneg {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hn : k ≤ Fintype.card V) (hnonneg : 0 ≤ G.adjEigenvalues ⟨k - 1, by omega⟩ + 1) :
    (G.adjEigenvalues ⟨k - 1, by omega⟩ + 1) / (Fintype.card V : ℝ) ≤ nikiforovConst k := by
  rw [nikiforovConst_def]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ((Fintype.card V : ℝ) * ε))
  let t : ℕ := m + 1; have ht : 1 ≤ t := Nat.succ_pos m
  have ⟨hn_pos, ht_pos⟩ : (0 : ℝ) < Fintype.card V ∧ (0 : ℝ) < t :=
    ⟨Nat.cast_pos.mpr (by omega), by positivity⟩
  have hcard_H : k ≤ Fintype.card (V × Fin t) := by
    rw [Fintype.card_prod, Fintype.card_fin]; have := Nat.mul_le_mul hn ht; omega
  have hsup := le_csSup (nikiforovSet_bddAbove k)
    (adjEigenvalues_div_card_mem_nikiforovSet (cliqueBlowup G t) hk hcard_H)
  rw [adjEigenvalues_cliqueBlowup G hk hn ht hnonneg, show (Fintype.card (V × Fin t) : ℝ) =
    Fintype.card V * t by simp [Fintype.card_prod, Fintype.card_fin]] at hsup
  have hident : ((t : ℝ) * (G.adjEigenvalues ⟨k - 1, by omega⟩ + 1) - 1) / (Fintype.card V * t) =
      (G.adjEigenvalues ⟨k - 1, by omega⟩ + 1) / Fintype.card V - 1 / (Fintype.card V * t) := by
    field_simp [hn_pos.ne', ht_pos.ne']
  have hgt : 1 / ((Fintype.card V : ℝ) * ε) < t := by linarith [show (m : ℝ) < t by simp [t]]
  have hinv_lt : 1 / ((Fintype.card V : ℝ) * t) < ε := (div_lt_iff₀ (mul_pos hn_pos ht_pos)).mpr
    (by linarith [(div_lt_iff₀ (mul_pos hn_pos hε)).mp hgt])
  linarith
/-- If `G` on `|V| ≥ k` vertices (`k ≥ 2`) attains `λ_k(G) = α_k |V| - 1`, then `α_k ≤ c_k`. -/
theorem alphaConst_le_nikiforovConst_of_adjEigenvalues_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hn : k ≤ Fintype.card V)
    (heq : G.adjEigenvalues ⟨k - 1, by omega⟩ = alphaConst k * (Fintype.card V : ℝ) - 1) :
    alphaConst k ≤ nikiforovConst k := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hnonneg : 0 ≤ G.adjEigenvalues ⟨k - 1, by omega⟩ + 1 := by
    rw [heq, sub_add_cancel]; exact mul_nonneg (alphaConst_pos hk).le hn_pos.le
  have hle := div_le_nikiforovConst_of_adjEigenvalues_add_one_nonneg G (by omega) hn hnonneg
  rwa [heq, sub_add_cancel, mul_div_cancel_right₀ _ hn_pos.ne'] at hle
/-- Extremal `(1, α)`-equiangular lines (`N = (r + 1).choose 2`) imply `α_{r + 1} ≤ c_{r + 1}`. -/
theorem alphaConst_succ_le_nikiforovConst_of_extremal_equiangular {r N : ℕ}
    {Φ : Matrix (Fin r) (Fin N) ℝ} {α : ℝ} (hr : 2 ≤ r) (hΦ : Matrix.IsEquiangular Φ 1 α)
    (hα : α < 1) (hN : N = Nat.choose (r + 1) 2) : alphaConst (r + 1) ≤ nikiforovConst (r + 1) := by
  classical
  have h2N : 2 * N = (r + 1) * r := by rw [hN, ← card_upperIdx, two_mul_card_upperIdx]
  have hr_card : r + 1 ≤ Fintype.card (Fin N × Bool) := by
    have := Nat.mul_le_mul_left (r + 1) hr; simp; omega
  exact alphaConst_le_nikiforovConst_of_adjEigenvalues_eq (seidelDoubleCover Φ) (by omega) hr_card
    (adjEigenvalues_seidelDoubleCover_eq_alphaConst hr hΦ hα hN (by omega))

/-! ### 4. Concrete Tightness Witnesses for `k = 2, 3, 4` -/

/-- Every adjacency eigenvalue of the edgeless graph `⊥` on `Fin n` is `0`. -/
private theorem adjEigenvalues_bot {n : ℕ} (idx : Fin (Fintype.card (Fin n))) :
    (⊥ : SimpleGraph (Fin n)).adjEigenvalues idx = 0 := by
  have h0 : (⊥ : SimpleGraph (Fin n)).adjMatrix ℝ = 0 := by ext; simp [SimpleGraph.adjMatrix_apply]
  have hf : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) = Fintype.card (Fin n) :=
    by simp [finrank_euclideanSpace]
  have hlt := idx.isLt; rw [SimpleGraph.adjEigenvalues_def]
  exact eigenvalues₀_eq_of_subspaces (⊥ : SimpleGraph (Fin n)).isHermitian_adjMatrix_real idx 0
    ⟨⊤, by rw [hf]; omega, fun _ _ ↦ by simp [h0]⟩ ⟨⊤, by rw [hf]; omega, fun _ _ ↦ by simp [h0]⟩
/-- Universal disjoint-clique lower bound `1 / k ≤ nikiforovConst k` for every `k ≥ 1`. -/
theorem one_div_le_nikiforovConst {k : ℕ} (hk : 1 ≤ k) : 1 / (k : ℝ) ≤ nikiforovConst k := by
  simpa [Fintype.card_fin, adjEigenvalues_bot] using
    div_le_nikiforovConst_of_adjEigenvalues_add_one_nonneg (⊥ : SimpleGraph (Fin k)) hk
      (by rw [Fintype.card_fin]) (by simp [adjEigenvalues_bot])
/-- Exact second eigenvalue `λ_2 = 0 = α_2 * 2 - 1` of the 2-vertex edgeless graph `⊥`. -/
theorem adjEigenvalues_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).adjEigenvalues ⟨1, by decide⟩ = 0 ∧
    (⊥ : SimpleGraph (Fin 2)).adjEigenvalues ⟨1, by decide⟩ =
      alphaConst 2 * (Fintype.card (Fin 2) : ℝ) - 1 :=
  ⟨adjEigenvalues_bot _, by rw [adjEigenvalues_bot, alphaConst_two, Fintype.card_fin]; norm_num⟩
/-- Balanced complete bipartite graph `K_{2,2}` on `Fin 4` (complement of `K_2 ⊔ K_2`). -/
def completeBipartiteTwoTwo : SimpleGraph (Fin 4) :=
  { Adj := fun i j ↦ i.val / 2 ≠ j.val / 2
    symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ h rfl⟩ }
@[simp, grind =] theorem completeBipartiteTwoTwo_adj (i j : Fin 4) :
    completeBipartiteTwoTwo.Adj i j ↔ i.val / 2 ≠ j.val / 2 := by rfl
/-- Computable decidability of adjacency in `completeBipartiteTwoTwo`. -/
instance instDecidableRelCompleteBipartiteTwoTwoAdj :
    DecidableRel completeBipartiteTwoTwo.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i.val / 2 ≠ j.val / 2))
/-- Counterexample to `λ_k(K_{t,...,t}) ≥ n / k - 1` (`main.tex:118`): on `K_{2,2}`
(`n = 4, k = 2`), `λ_2(K_{2,2}) = 0 < 1 = 4 / 2 - 1`. -/
theorem adjEigenvalues_completeBipartiteTwoTwo_one_le_zero :
    completeBipartiteTwoTwo.adjEigenvalues ⟨1, by decide⟩ ≤ 0 := by
  have hquad (x : EuclideanSpace ℝ (Fin 4)) :
      ⟪Matrix.toEuclideanLin (completeBipartiteTwoTwo.adjMatrix ℝ) x, x⟫_ℝ =
        2 * (x.ofLp 0 + x.ofLp 1) * (x.ofLp 2 + x.ofLp 3) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, SimpleGraph.adjMatrix_apply,
      completeBipartiteTwoTwo_adj]; norm_num; ring
  let diffLM : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (x.ofLp 0 + x.ofLp 1) - (x.ofLp 2 + x.ofLp 3)
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  let sumLM : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (x.ofLp 0 + x.ofLp 1) + (x.ofLp 2 + x.ofLp 3)
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  have hker_dim (f : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ) :
      3 ≤ Module.finrank ℝ (LinearMap.ker f) := by
    have hrnk := LinearMap.finrank_range_add_finrank_ker f
    have hrng : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range f)
    rw [finrank_euclideanSpace, Fintype.card_fin] at hrnk; omega
  have hzero : completeBipartiteTwoTwo.adjEigenvalues ⟨1, by decide⟩ = 0 := by
    rw [SimpleGraph.adjEigenvalues_def]
    refine eigenvalues₀_eq_of_subspaces completeBipartiteTwoTwo.isHermitian_adjMatrix_real
      ⟨1, by decide⟩ 0 ?_ ?_
    · refine ⟨LinearMap.ker diffLM, by have := hker_dim diffLM; dsimp; omega, fun x hx ↦ ?_⟩
      have heq : x.ofLp 2 + x.ofLp 3 = x.ofLp 0 + x.ofLp 1 := (sub_eq_zero.mp hx).symm
      rw [hquad, heq, zero_mul]; nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1)]
    · refine ⟨LinearMap.ker sumLM, ?_, fun x hx ↦ ?_⟩
      · have hdim := hker_dim sumLM
        have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
        change Fintype.card (Fin 4) - 1 ≤ Module.finrank ℝ (LinearMap.ker sumLM)
        omega
      · have heq : x.ofLp 2 + x.ofLp 3 = -(x.ofLp 0 + x.ofLp 1) := by
          have h : (x.ofLp 0 + x.ofLp 1) + (x.ofLp 2 + x.ofLp 3) = 0 := hx; linarith
        rw [hquad, heq, zero_mul]; nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1)]
  exact hzero.le
/-- The 4-vertex graph `K_2 ⊔ K_2` consisting of two vertex-disjoint edges `{0, 1}` and `{2, 3}`. -/
def disjointCliquesFinFour : SimpleGraph (Fin 4) :=
  { Adj := fun i j ↦ i.val / 2 = j.val / 2 ∧ i ≠ j
    symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩, loopless := ⟨fun _ ⟨_, h2⟩ ↦ h2 rfl⟩ }
@[simp, grind =] theorem disjointCliquesFinFour_adj (i j : Fin 4) :
    disjointCliquesFinFour.Adj i j ↔ i.val / 2 = j.val / 2 ∧ i ≠ j := by rfl
/-- Computable decidability of adjacency in `disjointCliquesFinFour`. -/
instance instDecidableRelDisjointCliquesFinFourAdj : DecidableRel disjointCliquesFinFour.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i.val / 2 = j.val / 2 ∧ i ≠ j))
/-- Exact second eigenvalue `λ_2 = 1 = α_2 * 4 - 1` of `K_2 ⊔ K_2` on `Fin 4`. -/
theorem adjEigenvalues_disjointCliquesFinFour :
    disjointCliquesFinFour.adjEigenvalues ⟨1, by decide⟩ = 1 ∧
      disjointCliquesFinFour.adjEigenvalues ⟨1, by decide⟩ =
        alphaConst 2 * (Fintype.card (Fin 4) : ℝ) - 1 := by
  let iso : disjointCliquesFinFour ≃g cliqueBlowup (⊥ : SimpleGraph (Fin 2)) 2 :=
    { toEquiv := (finProdFinEquiv (m := 2) (n := 2)).symm
      map_rel_iff' := by intro a b; revert a b; decide }
  have hiso := congrFun (SimpleGraph.Iso.adjEigenvalues_eq iso) ⟨1, by decide⟩
  simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk] at hiso
  have hblow := adjEigenvalues_cliqueBlowup (⊥ : SimpleGraph (Fin 2)) (k := 2) (t := 2)
    (by decide) (by decide) (by decide) (by simp [adjEigenvalues_bot])
  have h1 : disjointCliquesFinFour.adjEigenvalues ⟨1, by decide⟩ = 1 := by
    rw [hiso, hblow, adjEigenvalues_bot]; norm_num
  exact ⟨h1, by rw [h1, alphaConst_two, Fintype.card_fin]; norm_num⟩
/-- Sharp lower bound `1 / 2 ≤ nikiforovConst 2` (`α_2 ≤ c_2`). -/
theorem one_half_le_nikiforovConst_two : (1 : ℝ) / 2 ≤ nikiforovConst 2 := by
  simpa using one_div_le_nikiforovConst (k := 2) (by decide)
/-- Explicit `2 × 3` matrix `(1, 0)`, `(-1/2, √3/2)`, `(-1/2, -√3/2)` of 3 equiangular lines. -/
noncomputable def equiangularLinesDimTwo : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => -1 / 2 | ⟨1, _⟩, ⟨1, _⟩ => Real.sqrt 3 / 2
    | ⟨0, _⟩, ⟨2, _⟩ => -1 / 2 | ⟨1, _⟩, ⟨2, _⟩ => -Real.sqrt 3 / 2
/-- `equiangularLinesDimTwo` is `(1, 1 / 2)`-equiangular. -/
theorem isEquiangular_equiangularLinesDimTwo :
    Matrix.IsEquiangular equiangularLinesDimTwo 1 (1 / 2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  rw [Matrix.isEquiangular_iff]; refine ⟨by norm_num, by norm_num, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.frameCol_apply, Real.norm_eq_abs, sq_abs]
    fin_cases j <;> simp only [equiangularLinesDimTwo, Matrix.of_apply] <;> nlinarith [h3]
  · rw [Real.norm_eq_abs, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.frameCol_apply, RCLike.inner_apply, conj_trivial]
    fin_cases j <;> fin_cases k <;> try exact absurd rfl hjk
    all_goals simp only [equiangularLinesDimTwo, Matrix.of_apply]
    all_goals rw [abs_eq (by positivity : (0 : ℝ) ≤ 1 / 2)]; right; nlinarith [h3]
/-- Exact third eigenvalue `λ_3 = 1 = α_3 * 6 - 1` of the 6-vertex Seidel double cover. -/
theorem adjEigenvalues_seidelDoubleCover_equiangularLinesDimTwo
    [DecidableRel (seidelDoubleCover equiangularLinesDimTwo).Adj] :
    (seidelDoubleCover equiangularLinesDimTwo).adjEigenvalues ⟨2, by decide⟩ = 1 ∧
      (seidelDoubleCover equiangularLinesDimTwo).adjEigenvalues ⟨2, by decide⟩ =
        alphaConst 3 * (Fintype.card (Fin 3 × Bool) : ℝ) - 1 := by
  have heq := adjEigenvalues_seidelDoubleCover_eq_alphaConst (by decide)
    isEquiangular_equiangularLinesDimTwo (by norm_num) (by decide) (by decide)
  exact ⟨by
    rw [heq, alphaConst_three, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; norm_num,
    heq⟩
/-- Sharp lower bound `1 / 3 ≤ nikiforovConst 3` (`α_3 ≤ c_3`). -/
theorem one_third_le_nikiforovConst_three : (1 : ℝ) / 3 ≤ nikiforovConst 3 := by
  rw [← alphaConst_three]; exact alphaConst_succ_le_nikiforovConst_of_extremal_equiangular
    (by decide) isEquiangular_equiangularLinesDimTwo (by norm_num) (by decide)
private noncomputable def goldenRatioVal : ℝ := (1 + Real.sqrt 5) / 2
private noncomputable def icosahedralScale : ℝ := Real.sqrt (1 + goldenRatioVal ^ 2)
private noncomputable def icosahedralRaw : Fin 6 → Fin 3 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨2, _⟩ => goldenRatioVal
  | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨2, _⟩ => -goldenRatioVal
  | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => goldenRatioVal | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨3, _⟩, ⟨0, _⟩ => 1 | ⟨3, _⟩, ⟨1, _⟩ => -goldenRatioVal | ⟨3, _⟩, ⟨2, _⟩ => 0
  | ⟨4, _⟩, ⟨0, _⟩ => goldenRatioVal | ⟨4, _⟩, ⟨1, _⟩ => 0 | ⟨4, _⟩, ⟨2, _⟩ => 1
  | ⟨5, _⟩, ⟨0, _⟩ => -goldenRatioVal | ⟨5, _⟩, ⟨1, _⟩ => 0 | ⟨5, _⟩, ⟨2, _⟩ => 1
/-- Explicit `3 × 6` matrix of normalized icosahedral vertices forming 6 equiangular lines. -/
noncomputable def equiangularLinesDimThree : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ icosahedralRaw j i / icosahedralScale
private lemma one_div_sqrt_five_lt_one : 1 / Real.sqrt 5 < 1 := by
  rw [div_lt_one (by positivity), show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
/-- `equiangularLinesDimThree` is `(1, 1 / √5)`-equiangular. -/
theorem isEquiangular_equiangularLinesDimThree :
    Matrix.IsEquiangular equiangularLinesDimThree 1 (1 / Real.sqrt 5) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have ⟨hφ_pos, hφ_sq⟩ : 0 < goldenRatioVal ∧ goldenRatioVal ^ 2 = goldenRatioVal + 1 :=
    ⟨by unfold goldenRatioVal; positivity, by unfold goldenRatioVal; nlinarith [h5]⟩
  have hc_sq : icosahedralScale ^ 2 = 1 + goldenRatioVal ^ 2 := Real.sq_sqrt (by positivity)
  have hc_pos : 0 < icosahedralScale ^ 2 := by linarith [sq_nonneg goldenRatioVal]
  have hc_mul : 1 + goldenRatioVal ^ 2 = Real.sqrt 5 * goldenRatioVal := by
    unfold goldenRatioVal; nlinarith [h5]
  rw [Matrix.isEquiangular_iff]; refine ⟨by norm_num, by positivity, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · have hraw : ∑ i : Fin 3, icosahedralRaw j i ^ 2 = 1 + goldenRatioVal ^ 2 := by
      rw [Fin.sum_univ_three]; fin_cases j <;> simp only [icosahedralRaw] <;> ring
    rw [EuclideanSpace.norm_sq_eq]; simp only [Matrix.frameCol_apply, Real.norm_eq_abs, sq_abs,
      equiangularLinesDimThree, Matrix.of_apply, div_pow, ← Finset.sum_div, hraw, hc_sq]
    exact div_self (by positivity)
  · have hraw_sq :
        (∑ i : Fin 3, icosahedralRaw k i * icosahedralRaw j i) ^ 2 = goldenRatioVal ^ 2 := by
      rw [Fin.sum_univ_three]; fin_cases j <;> fin_cases k <;>
        first | exact absurd rfl hjk | (simp only [icosahedralRaw]; nlinarith [hφ_sq])
    have hraw_abs : |∑ i : Fin 3, icosahedralRaw k i * icosahedralRaw j i| = goldenRatioVal :=
      (sq_eq_sq₀ (abs_nonneg _) hφ_pos.le).mp (by rw [sq_abs]; exact hraw_sq)
    rw [Real.norm_eq_abs, PiLp.inner_apply]; simp only [Matrix.frameCol_apply, RCLike.inner_apply,
      conj_trivial, equiangularLinesDimThree, Matrix.of_apply, div_mul_div_comm, ← sq,
      ← Finset.sum_div]
    rw [abs_div, hraw_abs, abs_of_pos hc_pos, hc_sq, hc_mul]
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 5)).ne', hφ_pos.ne']
/-- Exact fourth eigenvalue `λ_4 = √5 = α_4 * 12 - 1` of the 12-vertex icosahedral double cover. -/
theorem adjEigenvalues_seidelDoubleCover_equiangularLinesDimThree
    [DecidableRel (seidelDoubleCover equiangularLinesDimThree).Adj] :
    (seidelDoubleCover equiangularLinesDimThree).adjEigenvalues ⟨3, by decide⟩ = Real.sqrt 5 ∧
      (seidelDoubleCover equiangularLinesDimThree).adjEigenvalues ⟨3, by decide⟩ =
        alphaConst 4 * (Fintype.card (Fin 6 × Bool) : ℝ) - 1 := by
  have heq := adjEigenvalues_seidelDoubleCover_eq_alphaConst (by decide)
    isEquiangular_equiangularLinesDimThree one_div_sqrt_five_lt_one (by decide) (by decide)
  exact ⟨by rw [heq, alphaConst_four]; simp [Fintype.card_prod, Fintype.card_fin], heq⟩
/-- Sharp lower bound `alphaConst 4 ≤ nikiforovConst 4` (`(√5 + 1) / 12 ≤ c_4`). -/
theorem alphaConst_four_le_nikiforovConst_four : alphaConst 4 ≤ nikiforovConst 4 :=
  alphaConst_succ_le_nikiforovConst_of_extremal_equiangular (by decide)
    isEquiangular_equiangularLinesDimThree one_div_sqrt_five_lt_one (by decide)
/-- Strict inequality `1 / 4 < alphaConst 4 = (√5 + 1) / 12` (Linz's disproof of `c_4 = 1 / 4`). -/
theorem one_fourth_lt_alphaConst_four : (1 : ℝ) / 4 < alphaConst 4 := by
  rw [alphaConst_four]; linarith [show (2 : ℝ) < Real.sqrt 5 by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)]
/-- Strict lower bound `1 / 4 < nikiforovConst 4`, confirming that `c_4 ≠ 1 / 4`. -/
theorem one_fourth_lt_nikiforovConst_four : (1 : ℝ) / 4 < nikiforovConst 4 :=
  one_fourth_lt_alphaConst_four.trans_le alphaConst_four_le_nikiforovConst_four

end Papers.arxiv_2603_28738
