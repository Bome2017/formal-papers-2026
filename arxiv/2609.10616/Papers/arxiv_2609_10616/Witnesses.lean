module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Dbeibia, "A note on the Browder
   S-spectrum of a bounded quaternionic operator", arXiv:2609.10616,
   https://arxiv.org/abs/2609.10616. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10616.Characterization
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Intended-Domain Witnesses on Separable Quaternionic Hilbert Space $\ell^2(\mathbb{N}, \mathbb{H})$

This module constructs concrete non-degenerate operators on the nonzero separable right
quaternionic Hilbert space `QuatL2 := lp (fun _ : ℕ ↦ ℍ) 2` ($\ell^2(\mathbb{N}, \mathbb{H})$),
verifying joint intended-domain non-vacuity and strict separation of spectral strata for the
main theorems in `Papers.arxiv_2609_10616`:

- `Papers.arxiv_2609_10616.QuatL2`: separable infinite-dimensional right quaternionic Hilbert
  space $\ell^2(\mathbb{N}, \mathbb{H})$ (`Nontrivial`, `TopologicalSpace.SeparableSpace`,
  `InnerProductSpace ℝ`, `CompleteSpace`, `Module ℍᵐᵒᵖ`, `IsBoundedSMul ℍᵐᵒᵖ`).
- `Papers.arxiv_2609_10616.opLeftCoord0`: bounded right $\mathbb{H}$-linear rank-one operator
  acting on coordinate $0$ by left multiplication by $a \in \mathbb{H}$, with finite range and
  compactness (`opLeftCoord0_mem_Boo`, `opLeftCoord0_mem_CA_inter_Boo`).
- `Papers.arxiv_2609_10616.opLeftAll`: bounded right $\mathbb{H}$-linear operator acting
  diagonally on all coordinates by left multiplication by $a \in \mathbb{H}$; for
  $a = \mathbf{i}$, $Q_{\mathbf{i}}(\mathrm{opLeftAll}\,\mathbf{i}) = 0$ is nilpotent so
   gives $\sigma_S(\mathrm{opLeftAll}\,\mathbf{i}) = [\mathbf{i}] = \mathbb{S}$.
- Non-vacuity and strict separation for `opLeftCoord0 unitI`:
  $0 \in \sigma_b^S(A)$ (`zero_mem_sigb_opLeftCoord0_unitI`),
  $\mathbf{i} \in \sigma_S(A) \setminus \sigma_b^S(A)$ and
  $\mathbf{i} \in \sigma_d^S(A)$ (`unitI_mem_sS_sdiff_sigb_opLeftCoord0_unitI`),
  hence $\sigma_b^S(A) \subsetneq \sigma_S(A)$ with non-real $S$-eigenvalue of finite type,
  and joint instantiation of , , ,
  and  on `(QuatL2, opLeftCoord0 unitI, opLeftCoord0 1)`.

## Source correspondence

- `Arxiv_paper.tex`: standing assumptions on $V$ (Section 2,
  line 99) and non-vacuity/separation of $\sigma_b^S(A)$, $\sigma_d^S(A)$, $\sigma_S(A)$, and
  $\mathcal{C}_A \cap \mathcal{B}_{00}(V)$ in Sections 2–4.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Submodule
open scoped ENNReal Quaternion

namespace Papers.arxiv_2609_10616

/-! ### 1. Separable right quaternionic Hilbert space `QuatL2` -/

/-- The canonical nonzero separable infinite-dimensional right quaternionic Hilbert space
$\ell^2(\mathbb{N}, \mathbb{H})$. -/
noncomputable abbrev QuatL2 := lp (fun _ : ℕ ↦ ℍ) 2

/-- Separability of $\ell^2(\mathbb{N}, \mathbb{H})$. -/
theorem separableSpace_QuatL2 : TopologicalSpace.SeparableSpace QuatL2 := by
  have hQ : TopologicalSpace.SeparableSpace ℍ := by
    have hcont : Continuous (Quaternion.linearIsometryEquivTuple.symm :
        EuclideanSpace ℝ (Fin 4) → ℍ) := Quaternion.linearIsometryEquivTuple.symm.continuous
    exact (Quaternion.linearIsometryEquivTuple.symm.surjective.denseRange).separableSpace hcont
  exact lp.separableSpace (by norm_num)

/-- Nontriviality of $\ell^2(\mathbb{N}, \mathbb{H})$. -/
theorem nontrivial_QuatL2 : Nontrivial QuatL2 := by
  refine ⟨⟨lp.single (E := fun _ : ℕ ↦ ℍ) (2 : ℝ≥0∞) (0 : ℕ) (1 : ℍ), 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun f : QuatL2 ↦ f 0) h
  simp at h0

/-! ### 2. Concrete bounded right $\mathbb{H}$-linear operators on `QuatL2` -/

/-- Operator norm bound on each summand of `opLeftCoord0 a`. -/
theorem leftMulQuatCLM_norm_bound (a : ℍ) (n : ℕ) :
    ‖if n = 0 then (LinearMap.mul ℝ ℍ a).toContinuousLinearMap else 0‖ ≤ ‖a‖ := by
  split_ifs
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x ↦ ?_
    change ‖a * x‖ ≤ ‖a‖ * ‖x‖
    rw [norm_mul]
  · simp [norm_nonneg a]

/-- Bounded right $\mathbb{H}$-linear operator on $\ell^2(\mathbb{N}, \mathbb{H})$ acting by
left multiplication by $a$ on coordinate $0$ and zero elsewhere. -/
noncomputable def opLeftCoord0 (a : ℍ) : QuatL2 →L[ℍᵐᵒᵖ] QuatL2 where
  toFun := lp.mapCLM (𝕜 := ℝ) (2 : ℝ≥0∞)
    (fun n : ℕ ↦ if n = 0 then (LinearMap.mul ℝ ℍ a).toContinuousLinearMap else 0)
    (norm_nonneg a) (leftMulQuatCLM_norm_bound a)
  map_add' := ContinuousLinearMap.map_add _
  map_smul' c x := by
    let f : QuatL2 →L[ℝ] QuatL2 := lp.mapCLM (𝕜 := ℝ) (2 : ℝ≥0∞)
      (fun n : ℕ ↦ if n = 0 then (LinearMap.mul ℝ ℍ a).toContinuousLinearMap else 0)
      (norm_nonneg a) (leftMulQuatCLM_norm_bound a)
    have hf : ∀ (y : QuatL2) (k : ℕ), f y k = if k = 0 then a * y 0 else 0 := fun y k ↦ by
      have h := DFunLike.congr_fun (lp.evalCLM_comp_mapCLM (𝕜 := ℝ) (p := (2 : ℝ≥0∞))
        (fun n : ℕ ↦ if n = 0 then (LinearMap.mul ℝ ℍ a).toContinuousLinearMap else 0)
        (norm_nonneg a) (leftMulQuatCLM_norm_bound a) k) y
      dsimp only [ContinuousLinearMap.comp_apply, lp.evalCLM_apply] at h
      change f y k = _ at h
      rw [h]
      split_ifs with hk
      · subst hk; rfl
      · rfl
    refine lp.ext (funext fun n ↦ ?_)
    have hl : f (c • x) n = if n = 0 then a * (c • x) 0 else 0 := hf (c • x) n
    have hr : ((RingHom.id ℍᵐᵒᵖ c) • f x) n = c • (f x n) := rfl
    rw [hl, hr, hf x n]
    split_ifs with hn
    · change a * (x 0 * MulOpposite.unop c) = (a * x 0) * MulOpposite.unop c
      rw [mul_assoc]
    · simp
  cont := ContinuousLinearMap.continuous _

@[simp]
theorem opLeftCoord0_apply (a : ℍ) (x : QuatL2) (n : ℕ) :
    opLeftCoord0 a x n = if n = 0 then a * x 0 else 0 := by
  have h := DFunLike.congr_fun (lp.evalCLM_comp_mapCLM (𝕜 := ℝ) (p := (2 : ℝ≥0∞))
    (fun n : ℕ ↦ if n = 0 then (LinearMap.mul ℝ ℍ a).toContinuousLinearMap else 0)
    (norm_nonneg a) (leftMulQuatCLM_norm_bound a) n) x
  dsimp only [ContinuousLinearMap.comp_apply, lp.evalCLM_apply] at h
  change opLeftCoord0 a x n = _ at h
  rw [h]
  split_ifs with hn
  · subst hn; rfl
  · rfl

private lemma opLeftCoord0_mul (a b : ℍ) :
    opLeftCoord0 a * opLeftCoord0 b = opLeftCoord0 (a * b) := by
  ext1 x
  refine lp.ext (funext fun n ↦ ?_)
  change opLeftCoord0 a (opLeftCoord0 b x) n = opLeftCoord0 (a * b) x n
  simp [opLeftCoord0_apply, mul_assoc]

/-- Operator norm bound for left multiplication on $\mathbb{H}$. -/
theorem norm_leftMulQuatCLM_le (a : ℍ) :
    ‖(LinearMap.mul ℝ ℍ a).toContinuousLinearMap‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x ↦ ?_
  change ‖a * x‖ ≤ ‖a‖ * ‖x‖
  rw [norm_mul]

/-- Bounded right $\mathbb{H}$-linear operator on $\ell^2(\mathbb{N}, \mathbb{H})$ acting by
left multiplication by $a \in \mathbb{H}$ on every coordinate. -/
noncomputable def opLeftAll (a : ℍ) : QuatL2 →L[ℍᵐᵒᵖ] QuatL2 where
  toFun := lp.mapCLM (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : ℕ ↦ (LinearMap.mul ℝ ℍ a).toContinuousLinearMap)
    (norm_nonneg a) (fun _ ↦ norm_leftMulQuatCLM_le a)
  map_add' := ContinuousLinearMap.map_add _
  map_smul' c x := by
    let f : QuatL2 →L[ℝ] QuatL2 := lp.mapCLM (𝕜 := ℝ) (2 : ℝ≥0∞)
      (fun _ : ℕ ↦ (LinearMap.mul ℝ ℍ a).toContinuousLinearMap)
      (norm_nonneg a) (fun _ ↦ norm_leftMulQuatCLM_le a)
    have hf : ∀ (y : QuatL2) (k : ℕ), f y k = a * y k := fun y k ↦
      DFunLike.congr_fun (lp.evalCLM_comp_mapCLM (𝕜 := ℝ) (p := (2 : ℝ≥0∞))
        (fun _ : ℕ ↦ (LinearMap.mul ℝ ℍ a).toContinuousLinearMap)
        (norm_nonneg a) (fun _ ↦ norm_leftMulQuatCLM_le a) k) y
    refine lp.ext (funext fun n ↦ ?_)
    have hl : f (c • x) n = a * (c • x) n := hf (c • x) n
    have hr : ((RingHom.id ℍᵐᵒᵖ c) • f x) n = c • (f x n) := rfl
    rw [hl, hr, hf x n]
    change a * (x n * MulOpposite.unop c) = (a * x n) * MulOpposite.unop c
    rw [mul_assoc]
  cont := ContinuousLinearMap.continuous _

@[simp]
theorem opLeftAll_apply (a : ℍ) (x : QuatL2) (n : ℕ) :
    opLeftAll a x n = a * x n :=
  DFunLike.congr_fun (lp.evalCLM_comp_mapCLM (𝕜 := ℝ) (p := (2 : ℝ≥0∞))
    (fun _ : ℕ ↦ (LinearMap.mul ℝ ℍ a).toContinuousLinearMap)
    (norm_nonneg a) (fun _ ↦ norm_leftMulQuatCLM_le a) n) x

/-! ### 3. Joint non-vacuity and strict separation of $\sigma_b^S$, $\sigma_d^S$, $\sigma_S$ -/

/-- The standard imaginary quaternion $\mathbf{i} = (0, 1, 0, 0)$. -/
def unitI : ℍ := ⟨0, 1, 0, 0⟩

private lemma unitI_sq : unitI * unitI = -1 := by
  ext <;> simp [unitI]

private lemma unitI_norm : ‖unitI‖ = 1 := by
  have hsq : Quaternion.normSq unitI = 1 := by simp [unitI, Quaternion.normSq_def']
  rw [Quaternion.normSq_eq_norm_mul_self, ← sq] at hsq
  exact (sq_eq_one_iff.mp hsq).resolve_right fun hneg ↦ by linarith [norm_nonneg unitI]

/-- Every operator `opLeftCoord0 a` with $a \neq 0$ has finite rank (`∈ Boo QuatL2`) and is
compact (`∈ Bo QuatL2`). -/
theorem opLeftCoord0_mem_Boo {a : ℍ} (ha : a ≠ 0) : opLeftCoord0 a ∈ Boo QuatL2 := by
  rw [mem_Boo_iff, LinearMap.HasFiniteRange]
  let e0 : QuatL2 := lp.single (E := fun _ : ℕ ↦ ℍ) (2 : ℝ≥0∞) (0 : ℕ) (1 : ℍ)
  have hrange : LinearMap.range (opLeftCoord0 a : QuatL2 →ₗ[ℍᵐᵒᵖ] QuatL2) =
      Submodule.span ℍᵐᵒᵖ {e0} := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨x, rfl⟩
      have hy : (opLeftCoord0 a : QuatL2 →ₗ[ℍᵐᵒᵖ] QuatL2) x =
          (MulOpposite.op (a * x 0)) • e0 := by
        refine lp.ext (funext fun n ↦ ?_)
        change opLeftCoord0 a x n = (MulOpposite.op (a * x 0) • e0) n
        rw [opLeftCoord0_apply]
        have hr : ((MulOpposite.op (a * x 0)) • e0) n = e0 n * (a * x 0) := rfl
        rw [hr]
        split_ifs with hn
        · subst hn; simp [e0]
        · simp [e0, Pi.single_eq_of_ne hn]
      rw [hy]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨lp.single (E := fun _ : ℕ ↦ ℍ) (2 : ℝ≥0∞) (0 : ℕ) a⁻¹, ?_⟩
      refine lp.ext (funext fun n ↦ ?_)
      change opLeftCoord0 a (lp.single (E := fun _ : ℕ ↦ ℍ) (2 : ℝ≥0∞) (0 : ℕ) a⁻¹) n = e0 n
      rw [opLeftCoord0_apply]
      split_ifs with hn
      · subst hn; simp [e0, mul_inv_cancel₀ ha]
      · simp [e0, Pi.single_eq_of_ne hn]
  rw [hrange]
  exact Submodule.fg_span_singleton e0

/-- `opLeftCoord0 b` belongs to the commuting finite-rank perturbation ideal
$\mathcal{C}_A \cap \mathcal{B}_{00}$ of `opLeftCoord0 a` whenever $a$ and $b \neq 0$ commute. -/
theorem opLeftCoord0_mem_CA_inter_Boo {a b : ℍ} (hb : b ≠ 0) (hcomm : Commute a b) :
    opLeftCoord0 b ∈ CA (opLeftCoord0 a) ∩ Boo QuatL2 := by
  refine ⟨⟨R2_Boo_subset_Bo (opLeftCoord0_mem_Boo hb), ?_⟩, opLeftCoord0_mem_Boo hb⟩
  rw [Commute, SemiconjBy, opLeftCoord0_mul, opLeftCoord0_mul, hcomm.eq]

/-- Localization witness on `QuatL2`: $Q_{\mathbf{i}}(\mathrm{opLeftAll}\,\mathbf{i}) = 0$ is
nilpotent, so  yields $\sigma_S(\mathrm{opLeftAll}\,\mathbf{i}) = [\mathbf{i}] =
\mathbb{S}$. -/
theorem sS_opLeftAll_unitI :
    sS (opLeftAll unitI) = Quaternion.sAxialSphere unitI := by
  have : Nontrivial QuatL2 := nontrivial_QuatL2
  refine sS_eq_sAxialSphere_of_isNilpotent (opLeftAll unitI) ⟨1, ?_⟩
  rw [pow_one, Quaternion.sQuadraticPencil_def]
  have hre : unitI.re = 0 := rfl
  rw [hre, unitI_norm]
  ext1 x
  refine lp.ext (funext fun n ↦ ?_)
  have hsq : (opLeftAll unitI ^ 2) x n = - x n := by
    rw [sq]
    change opLeftAll unitI (opLeftAll unitI x) n = - x n
    rw [opLeftAll_apply, opLeftAll_apply, ← mul_assoc, unitI_sq, neg_one_mul]
  have hLHS : ((opLeftAll unitI ^ 2 - (2 * (0 : ℝ)) • opLeftAll unitI +
      ((1 : ℝ) ^ 2) • (1 : QuatL2 →L[ℍᵐᵒᵖ] QuatL2)) x) n =
      (opLeftAll unitI ^ 2) x n + x n := by
    simp
  rw [hLHS, hsq, neg_add_cancel]
  rfl

/-- Strict nonemptiness of the Browder $S$-spectrum: $0 \in \sigma_b^S(\mathrm{opLeftCoord0}\,
\mathbf{i})$. -/
theorem zero_mem_sigb_opLeftCoord0_unitI :
    (0 : ℍ) ∈ sigb (opLeftCoord0 unitI) := by
  rw [mem_sigb_iff]
  intro hBr
  have hQ0 : Quaternion.sQuadraticPencil (0 : ℍ) (opLeftCoord0 unitI) =
      - opLeftCoord0 1 := by
    rw [Quaternion.sQuadraticPencil_zero, sq, opLeftCoord0_mul, unitI_sq]
    ext1 x
    refine lp.ext (funext fun n ↦ ?_)
    change opLeftCoord0 (-1 : ℍ) x n = - (opLeftCoord0 1 x n)
    rw [opLeftCoord0_apply, opLeftCoord0_apply]
    split_ifs
    · simp
    · simp
  rw [hQ0] at hBr
  have hF : ((- opLeftCoord0 (1 : ℍ) : QuatL2 →L[ℍᵐᵒᵖ] QuatL2) :
      QuatL2 →ₗ[ℍᵐᵒᵖ] QuatL2).HasFiniteKernel := hBr.1.1
  let K := LinearMap.ker
    ((- opLeftCoord0 (1 : ℍ) : QuatL2 →L[ℍᵐᵒᵖ] QuatL2) : QuatL2 →ₗ[ℍᵐᵒᵖ] QuatL2)
  have : FiniteDimensional ℍᵐᵒᵖ K := hF
  let d : ℕ := Module.finrank ℍᵐᵒᵖ K
  let e : Fin (d + 1) → QuatL2 := fun k ↦
    lp.single (E := fun _ : ℕ ↦ ℍ) (2 : ℝ≥0∞) (k.1 + 1) (1 : ℍ)
  have he_ker : ∀ k : Fin (d + 1), e k ∈ K := by
    intro k
    rw [LinearMap.mem_ker]
    refine lp.ext (funext fun n ↦ ?_)
    change - (opLeftCoord0 1 (e k) n) = 0
    simp [opLeftCoord0_apply, e]
  let ek : Fin (d + 1) → K := fun k ↦ ⟨e k, he_ker k⟩
  have hli : LinearIndependent ℍᵐᵒᵖ ek := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h0 := congrArg (fun x : K ↦ (x.1 : QuatL2) (k.1 + 1)) hg
    have hsum_step : ∀ (s : Finset (Fin (d + 1))) (x : Fin (d + 1) → QuatL2),
        (∑ i ∈ s, x i) (k.1 + 1) = ∑ i ∈ s, (x i) (k.1 + 1) := by
      intro s x
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]
        rfl
    have hsum : (∑ i : Fin (d + 1), g i • ek i).1 (k.1 + 1) =
        ∑ i : Fin (d + 1), ((ek i).1 (k.1 + 1)) * MulOpposite.unop (g i) := by
      have hcoe : (∑ i : Fin (d + 1), g i • ek i).1 = ∑ i : Fin (d + 1), g i • e i := by
        induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          simp only [Finset.sum_insert has]
          change (g a • ek a + ∑ i ∈ s, g i • ek i).1 = g a • e a + ∑ i ∈ s, g i • e i
          rw [Submodule.coe_add, ih]
          rfl
      rw [hcoe, hsum_step]
      refine Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hsum] at h0
    have hterm : ∑ i : Fin (d + 1), ((ek i).1 (k.1 + 1)) * MulOpposite.unop (g i) =
        MulOpposite.unop (g k) := by
      rw [Finset.sum_eq_single k]
      · simp [ek, e]
      · intro i _ hik
        have hne : k.1 + 1 ≠ i.1 + 1 :=
          fun h ↦ hik (Fin.ext (by omega))
        simp [ek, e, Pi.single_eq_of_ne hne]
      · simp
    rw [hterm] at h0
    have h0' : MulOpposite.unop (g k) = 0 := by simpa using h0
    exact MulOpposite.unop_injective (by simpa using h0')
  have hle : d + 1 ≤ d := by
    have hcard := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin] at hcard
  omega

/-- Strict separation of $\sigma_b^S$ and $\sigma_S$ on `QuatL2`:
$\mathbf{i} \in \sigma_S(\mathrm{opLeftCoord0}\,\mathbf{i}) \setminus
\sigma_b^S(\mathrm{opLeftCoord0}\,\mathbf{i})$, so
$\mathbf{i} \in \sigma_d^S(\mathrm{opLeftCoord0}\,\mathbf{i})$. -/
theorem unitI_mem_sS_sdiff_sigb_opLeftCoord0_unitI :
    unitI ∈ sS (opLeftCoord0 unitI) ∧ unitI ∉ sigb (opLeftCoord0 unitI) ∧
      unitI ∈ sd (opLeftCoord0 unitI) := by
  have hsS : unitI ∈ sS (opLeftCoord0 unitI) := by
    rw [mem_sS_iff]
    intro ⟨u, hu⟩
    let e0 : QuatL2 := lp.single (E := fun _ : ℕ ↦ ℍ) (2 : ℝ≥0∞) (0 : ℕ) (1 : ℍ)
    have hre : unitI.re = 0 := rfl
    have hQ0 : Quaternion.sQuadraticPencil unitI (opLeftCoord0 unitI) e0 = 0 := by
      rw [Quaternion.sQuadraticPencil_def, hre, unitI_norm]
      refine lp.ext (funext fun n ↦ ?_)
      have hsq : (opLeftCoord0 unitI ^ 2) e0 n = - (e0 n) := by
        rw [sq]
        change opLeftCoord0 unitI (opLeftCoord0 unitI e0) n = - (e0 n)
        simp only [opLeftCoord0_apply]
        split_ifs with hn
        · subst hn; simp [e0, unitI_sq]
        · simp [e0, Pi.single_eq_of_ne hn]
      have hLHS : ((opLeftCoord0 unitI ^ 2 - (2 * (0 : ℝ)) • opLeftCoord0 unitI +
          ((1 : ℝ) ^ 2) • (1 : QuatL2 →L[ℍᵐᵒᵖ] QuatL2)) e0) n =
          (opLeftCoord0 unitI ^ 2) e0 n + e0 n := by
        simp
      rw [hLHS, hsq, neg_add_cancel]
      rfl
    have he0_zero : e0 = 0 := by
      have h1 := DFunLike.congr_fun (hu ▸ u.inv_val : u.inv *
        Quaternion.sQuadraticPencil unitI (opLeftCoord0 unitI) = 1) e0
      change u.inv (Quaternion.sQuadraticPencil unitI (opLeftCoord0 unitI) e0) = e0 at h1
      rw [hQ0, map_zero] at h1
      exact h1.symm
    have h0 := congrArg (fun f : QuatL2 ↦ f 0) he0_zero
    simp [e0] at h0
  have hnot_sigb : unitI ∉ sigb (opLeftCoord0 unitI) := by
    rw [mem_sigb_iff, not_not]
    have hre : unitI.re = 0 := rfl
    have hQ : Quaternion.sQuadraticPencil unitI (opLeftCoord0 unitI) =
        (1 : QuatL2 →L[ℍᵐᵒᵖ] QuatL2) - opLeftCoord0 1 := by
      rw [Quaternion.sQuadraticPencil_def, hre, unitI_norm]
      have hsq : opLeftCoord0 unitI ^ 2 = - opLeftCoord0 1 := by
        rw [sq, opLeftCoord0_mul, unitI_sq]
        ext1 x
        refine lp.ext (funext fun n ↦ ?_)
        change opLeftCoord0 (-1 : ℍ) x n = - (opLeftCoord0 1 x n)
        rw [opLeftCoord0_apply, opLeftCoord0_apply]
        split_ifs
        · simp
        · simp
      rw [hsq]
      simp [sub_eq_add_neg, add_comm]
    rw [hQ]
    exact one_sub_mem_Br_of_mem_Bo (R2_Boo_subset_Bo (opLeftCoord0_mem_Boo one_ne_zero))
  have hsd : unitI ∈ sd (opLeftCoord0 unitI) := by
    have hmem : unitI ∉ sigb (opLeftCoord0 unitI) := hnot_sigb
    rw [sigb_eq_sS_sdiff_sd] at hmem
    by_contra hnot
    exact hmem ⟨hsS, hnot⟩
  exact ⟨hsS, hnot_sigb, hsd⟩

/-- Joint intended-domain witness verifying all main conclusions simultaneously on the nonzero
separable right quaternionic Hilbert space `QuatL2` with `A = opLeftCoord0 unitI` and
`K = opLeftCoord0 1`:
- `QuatL2` is nontrivial and separable;
- `K ∈ CA A ∩ Boo QuatL2`;
- $\sigma_b^S(A) = \sigma_S(A) \setminus \sigma_d^S(A) = \bigcap_{K' \in \mathcal{C}_A}
  \sigma_S(A + K') = \bigcap_{K' \in \mathcal{C}_A \cap \mathcal{B}_{00}} \sigma_S(A + K')$ and
  $\sigma_b^S(A + K) = \sigma_b^S(A)$;
- $0 \in \sigma_b^S(A)$ while $\mathbf{i} \in \sigma_d^S(A) \subseteq \sigma_S(A) \setminus
  \sigma_b^S(A)$. -/
theorem joint_intended_domain_witness :
    Nontrivial QuatL2 ∧ TopologicalSpace.SeparableSpace QuatL2 ∧
      opLeftCoord0 (1 : ℍ) ∈ CA (opLeftCoord0 unitI) ∩ Boo QuatL2 ∧
      sigb (opLeftCoord0 unitI) = sS (opLeftCoord0 unitI) \ sd (opLeftCoord0 unitI) ∧
      sigb (opLeftCoord0 unitI) = ⋂ K' ∈ CA (opLeftCoord0 unitI), sS (opLeftCoord0 unitI + K') ∧
      sigb (opLeftCoord0 unitI) =
        ⋂ K' ∈ CA (opLeftCoord0 unitI) ∩ Boo QuatL2, sS (opLeftCoord0 unitI + K') ∧
      sigb (opLeftCoord0 unitI + opLeftCoord0 (1 : ℍ)) = sigb (opLeftCoord0 unitI) ∧
      (0 : ℍ) ∈ sigb (opLeftCoord0 unitI) ∧
      unitI ∈ sd (opLeftCoord0 unitI) ∧
      unitI ∉ sigb (opLeftCoord0 unitI) := by
  have hK : opLeftCoord0 (1 : ℍ) ∈ CA (opLeftCoord0 unitI) ∩ Boo QuatL2 :=
    opLeftCoord0_mem_CA_inter_Boo one_ne_zero (Commute.one_right unitI)
  obtain ⟨_, hnot_sigb, hsd⟩ := unitI_mem_sS_sdiff_sigb_opLeftCoord0_unitI
  exact ⟨nontrivial_QuatL2, separableSpace_QuatL2, hK,
    sigb_eq_sS_sdiff_sd (opLeftCoord0 unitI),
    sigb_eq_iInter_CA (opLeftCoord0 unitI),
    sigb_eq_iInter_CA_inter_Boo (opLeftCoord0 unitI),
    sigb_add_eq_sigb_of_mem_CA (opLeftCoord0 unitI) hK.1,
    zero_mem_sigb_opLeftCoord0_unitI, hsd, hnot_sigb⟩

end Papers.arxiv_2609_10616
