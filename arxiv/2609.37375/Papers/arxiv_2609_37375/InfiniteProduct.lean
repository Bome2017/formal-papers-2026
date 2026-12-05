module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2609_37375.InfiniteTensor

/-!
# Von Neumann's Complete Infinite Tensor Product, Product Vectors, and Sectors

This module constructs von Neumann's complete infinite tensor product Hilbert space
$\mathcal{H}_{\mathrm{reg}}^{\otimes \infty} = \bigoplus_{c}^{\ell^2} \mathcal{H}_{R_c}$,
infinite product vectors $\bigotimes_m r_m$, overlap inner products for strongly equivalent
sequences, and the incomplete tensor product sectors $\mathcal{H}_R$ as coordinate fibers for
Section 4 (`\label{sec:dichotomy}`, Definition 4.1 `\label{def:sectors}`) of Andrew Lesniewski,
*"Consistent histories and the ultrametric on infinite tensor products of Hilbert spaces"*
(`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `InfiniteTensorSpace`: von Neumann's complete infinite tensor product $\ell^2$ direct sum
  over `StrongEquivClass H`.
* `norm_one_sub_prod_le_sum`, `approxProductVec`, `cauchySeq_approxProductVec`,
  `sectorProductVec`, `infiniteProductVec`, `norm_infiniteProductVec`,
  `tendsto_inner_infiniteProductVec_of_strongEquiv`, `norm_inner_infiniteProductVec_of_strongEquiv`,
  `inner_infiniteProductVec_of_not_strongEquiv`: Cauchy convergence and inner products of infinite
  product vectors.
* `sectorSubspace`, `spliceRecordSeq`, `strongEquiv_spliceRecordSeq`,
  `single_mem_sectorSubspace`, `mem_sectorSubspace_iff`, `sectorSubspace_eq_of_strongEquiv`,
  `sectorSubspace_orthogonal_of_not_strongEquiv`, `sectorSubspace_orthogonal_of_not_weakEquiv`:
  incomplete tensor product sectors, coordinate characterization, and mutual orthogonality.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter
open scoped Real NNReal ENNReal ComplexInnerProductSpace BigOperators Topology TensorProduct lp

universe u

section InfiniteTensorProduct

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
/-- Von Neumann's complete infinite tensor product Hilbert space
$\mathcal{H}_{\mathrm{reg}}^{\otimes \infty} =
\bigoplus_{c \in \mathrm{StrongEquivClass}(H)}^{\ell^2} \mathcal{H}_{R_c}$. -/
abbrev InfiniteTensorSpace : Type u :=
  lp (fun c : StrongEquivClass H => IncompleteSector (Quotient.out c)) 2

/-- Elementary telescoping bound for products of complex numbers in the closed unit disk:
$|1 - \prod_{m \in s} f(m)| \le \sum_{m \in s} |1 - f(m)|$. -/
theorem norm_one_sub_prod_le_sum {α : Type*} (s : Finset α) (f : α → ℂ)
    (hf : ∀ m ∈ s, ‖f m‖ ≤ 1) :
    ‖(1 : ℂ) - ∏ m ∈ s, f m‖ ≤ ∑ m ∈ s, ‖(1 : ℂ) - f m‖ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      show (1 : ℂ) - f a * ∏ m ∈ s, f m = ((1 : ℂ) - f a) + f a * ((1 : ℂ) - ∏ m ∈ s, f m) by ring]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hf a (Finset.mem_cons_self a s)) (norm_nonneg _)).trans
      (by rw [one_mul]; exact ih fun m hm => hf m (Finset.mem_cons_of_mem hm))

/-- $N$-register product approximation to $\bigotimes_m r_m$ inside `IncompleteSector R₀`. -/
noncomputable def approxProductVec (R₀ R : RecordSeq H) (N : ℕ) : IncompleteSector R₀ :=
  embedIterated R₀ N (iteratedVec R.vec N)

theorem approxProductVec_def (R₀ R : RecordSeq H) (N : ℕ) :
    approxProductVec R₀ R N = embedIterated R₀ N (iteratedVec R.vec N) := by
  rfl

@[simp] theorem norm_approxProductVec (R₀ R : RecordSeq H) (N : ℕ) :
    ‖approxProductVec R₀ R N‖ = 1 := by
  rw [approxProductVec, (embedIterated R₀ N).norm_map, norm_iteratedVec R.norm_vec N]

theorem inner_approxProductVec_of_le (R₀ R R' : RecordSeq H) {M N : ℕ} (h : M ≤ N) :
    ⟪approxProductVec R₀ R M, approxProductVec R₀ R' N⟫ =
      (∏ m ∈ Finset.range M, ⟪R.vec m, R'.vec m⟫) *
        (∏ m ∈ Finset.Ico M N, ⟪R₀.vec m, R'.vec m⟫) := by
  rw [approxProductVec, approxProductVec, inner_embedIterated_of_le R₀ h,
    towerEmbed_iteratedVec R₀ R.vec h, inner_iteratedVec, ← Finset.prod_range_mul_prod_Ico _ h]
  exact congrArg₂ _
    (Finset.prod_congr rfl fun m hm => by simp [Finset.mem_range.mp hm])
    (Finset.prod_congr rfl fun m hm => by simp [not_lt.mpr (Finset.mem_Ico.mp hm).1])

theorem inner_approxProductVec_self_of_le (R₀ R : RecordSeq H) {M N : ℕ} (h : M ≤ N) :
    ⟪approxProductVec R₀ R M, approxProductVec R₀ R N⟫ =
      ∏ m ∈ Finset.Ico M N, ⟪R₀.vec m, R.vec m⟫ := by
  rw [inner_approxProductVec_of_le R₀ R R h,
    Finset.prod_eq_one (fun m _ => by rw [inner_self_eq_norm_sq_to_K, R.norm_vec m]; simp), one_mul]

/-- If $R \sim R_0$, the finite product approximations `approxProductVec R₀ R N` form a Cauchy
sequence in `IncompleteSector R₀`. -/
theorem cauchySeq_approxProductVec (R₀ : RecordSeq H) {R : RecordSeq H}
    (hRR₀ : StrongEquiv R R₀) : CauchySeq (approxProductVec R₀ R) := by
  have hR₀R := (strongEquiv_iff R₀ R).mp (strongEquiv_symm hRR₀)
  have hbound : ∀ {M N : ℕ}, M ≤ N →
      ‖approxProductVec R₀ R M - approxProductVec R₀ R N‖ ^ 2 ≤
        2 * ∑ m ∈ Finset.Ico M N, ‖(1 : ℂ) - ⟪R₀.vec m, R.vec m⟫‖ := by
    intro M N hMN
    have hsq : ‖approxProductVec R₀ R M - approxProductVec R₀ R N‖ ^ 2 =
        2 * (1 - (⟪approxProductVec R₀ R M, approxProductVec R₀ R N⟫).re) := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_approxProductVec, norm_approxProductVec]
      simp only [one_pow, RCLike.re_to_complex]; ring
    have hre : 1 - (⟪approxProductVec R₀ R M, approxProductVec R₀ R N⟫).re ≤
        ‖(1 : ℂ) - ⟪approxProductVec R₀ R M, approxProductVec R₀ R N⟫‖ := by
      simpa using Complex.re_le_norm ((1 : ℂ) - ⟪approxProductVec R₀ R M, approxProductVec R₀ R N⟫)
    have hprod : ‖(1 : ℂ) - ⟪approxProductVec R₀ R M, approxProductVec R₀ R N⟫‖ ≤
        ∑ m ∈ Finset.Ico M N, ‖(1 : ℂ) - ⟪R₀.vec m, R.vec m⟫‖ := by
      rw [inner_approxProductVec_self_of_le R₀ R hMN]
      exact norm_one_sub_prod_le_sum _ _ fun m _ =>
        pureFidelity_le_one (R₀.norm_vec m) (R.norm_vec m)
    linarith
  rw [Metric.cauchySeq_iff]; intro ε hε
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  let Stot := ∑' m, ‖(1 : ℂ) - ⟪R₀.vec m, R.vec m⟫‖
  rcases Filter.eventually_atTop.mp
      ((tendsto_order.mp hR₀R.hasSum.tendsto_sum_nat).1
        (Stot - ε ^ 2 / 2) (by linarith)) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun m hm n hn => ?_⟩
  have htail : ∀ {a b : ℕ}, N₀ ≤ a → a ≤ b →
      ∑ k ∈ Finset.Ico a b, ‖(1 : ℂ) - ⟪R₀.vec k, R.vec k⟫‖ < ε ^ 2 / 2 := fun {a b} ha hab => by
    have hle := hR₀R.sum_le_tsum (Finset.range b) fun _ _ => norm_nonneg _
    have hsp := Finset.sum_range_add_sum_Ico (fun k => ‖(1 : ℂ) - ⟪R₀.vec k, R.vec k⟫‖) hab
    linarith [hN₀ a ha]
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
  rw [dist_eq_norm]
  have hsq_lt : ‖approxProductVec R₀ R m - approxProductVec R₀ R n‖ ^ 2 < ε ^ 2 :=
    (hbound hmn).trans_lt (by linarith [htail hm hmn])
  exact (abs_lt_of_sq_lt_sq' hsq_lt hε.le).2

/-- The infinite product vector $\bigotimes_m r_m$ inside `IncompleteSector R₀` for $R \sim R_0$. -/
noncomputable def sectorProductVec (R₀ : RecordSeq H) {R : RecordSeq H}
    (hRR₀ : StrongEquiv R R₀) : IncompleteSector R₀ :=
  Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_approxProductVec R₀ hRR₀))

theorem tendsto_approxProductVec (R₀ : RecordSeq H) {R : RecordSeq H}
    (hRR₀ : StrongEquiv R R₀) :
    Tendsto (approxProductVec R₀ R) atTop (𝓝 (sectorProductVec R₀ hRR₀)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_approxProductVec R₀ hRR₀))

@[simp] theorem norm_sectorProductVec (R₀ : RecordSeq H) {R : RecordSeq H}
    (hRR₀ : StrongEquiv R R₀) : ‖sectorProductVec R₀ hRR₀‖ = 1 := by
  have htend := (tendsto_approxProductVec R₀ hRR₀).norm
  simp only [norm_approxProductVec] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

theorem sectorProductVec_eq_embedIterated_of_forall_ge (R₀ : RecordSeq H) {R : RecordSeq H}
    (hRR₀ : StrongEquiv R R₀) {N₀ : ℕ} (hEq : ∀ m ≥ N₀, R.vec m = R₀.vec m) :
    sectorProductVec R₀ hRR₀ = embedIterated R₀ N₀ (iteratedVec R.vec N₀) := by
  refine tendsto_nhds_unique (tendsto_approxProductVec R₀ hRR₀) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  rw [approxProductVec, ← embedIterated_towerEmbed_apply R₀ hN (iteratedVec R.vec N₀),
    towerEmbed_iteratedVec R₀ R.vec hN]
  exact congrArg (embedIterated R₀ N) (iteratedVec_congr fun m _ =>
    if hmN₀ : m < N₀ then by simp [hmN₀] else by simp [hmN₀, hEq m (not_lt.mp hmN₀)])

theorem tendsto_inner_sectorProductVec (R₀ : RecordSeq H) {R₁ R₂ : RecordSeq H}
    (h₁ : StrongEquiv R₁ R₀) (h₂ : StrongEquiv R₂ R₀) :
    Tendsto (fun N => ∏ m ∈ Finset.range N, ⟪R₁.vec m, R₂.vec m⟫) atTop
      (𝓝 ⟪sectorProductVec R₀ h₁, sectorProductVec R₀ h₂⟫) := by
  refine ((tendsto_approxProductVec R₀ h₁).inner (tendsto_approxProductVec R₀ h₂)).congr fun N => ?_
  rw [approxProductVec, approxProductVec, (embedIterated R₀ N).inner_map_map, inner_iteratedVec]

theorem strongEquiv_out (R : RecordSeq H) :
    StrongEquiv R (Quotient.out (Quotient.mk (strongEquivSetoid H) R)) :=
  strongEquiv_symm (Quotient.exact (Quotient.out_eq (Quotient.mk (strongEquivSetoid H) R)))

/-- The infinite product vector $\bigotimes_m r_m \in \mathcal{H}_{\mathrm{reg}}^{\otimes \infty}$
associated with a record sequence $R$, placed in the strong-equivalence coordinate `⟦R⟧`. -/
noncomputable def infiniteProductVec (R : RecordSeq H) : InfiniteTensorSpace H := by
  classical
  exact lp.single 2 (Quotient.mk (strongEquivSetoid H) R) (sectorProductVec _ (strongEquiv_out R))

theorem infiniteProductVec_eq_single_of_mk_eq
    {R : RecordSeq H} {c : StrongEquivClass H}
    (hc : Quotient.mk (strongEquivSetoid H) R = c)
    (hR : StrongEquiv R (Quotient.out c)) [DecidableEq (StrongEquivClass H)] :
    infiniteProductVec R = lp.single 2 c (sectorProductVec (Quotient.out c) hR) := by
  subst hc; unfold infiniteProductVec; congr 1; exact Subsingleton.elim _ _

@[simp] theorem infiniteProductVec_apply_of_ne (R : RecordSeq H) {c : StrongEquivClass H}
    (hc : c ≠ Quotient.mk (strongEquivSetoid H) R) : infiniteProductVec R c = 0 := by
  classical
  let c₀ : StrongEquivClass H := Quotient.mk (strongEquivSetoid H) R
  rw [infiniteProductVec_eq_single_of_mk_eq (c := c₀) rfl (strongEquiv_out R), lp.single_apply,
    Pi.single_eq_of_ne hc]

/-- Every infinite product vector $\bigotimes_m r_m$ has unit norm in `InfiniteTensorSpace H`. -/
@[simp] theorem norm_infiniteProductVec (R : RecordSeq H) : ‖infiniteProductVec R‖ = 1 := by
  classical
  let c₀ : StrongEquivClass H := Quotient.mk (strongEquivSetoid H) R
  rw [infiniteProductVec_eq_single_of_mk_eq (c := c₀) rfl (strongEquiv_out R),
    lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)), norm_sectorProductVec]

/-- For strongly equivalent sequences $R \sim R'$, the finite overlap products
$\prod_{m < N} \langle r_m, r'_m\rangle$ converge to
$\langle \bigotimes_m r_m, \bigotimes_m r'_m\rangle$. -/
theorem tendsto_inner_infiniteProductVec_of_strongEquiv {R R' : RecordSeq H}
    (h : StrongEquiv R R') :
    Tendsto (fun N => ∏ m ∈ Finset.range N, ⟪R.vec m, R'.vec m⟫) atTop
      (𝓝 ⟪infiniteProductVec R, infiniteProductVec R'⟫) := by
  classical
  let c : StrongEquivClass H := Quotient.mk (strongEquivSetoid H) R
  have hc : Quotient.mk (strongEquivSetoid H) R = c := rfl
  have hc' : Quotient.mk (strongEquivSetoid H) R' = c := Quotient.sound (strongEquiv_symm h)
  have hR : StrongEquiv R (Quotient.out c) := strongEquiv_out R
  have hR' : StrongEquiv R' (Quotient.out c) := strongEquiv_trans (strongEquiv_symm h) hR
  rw [infiniteProductVec_eq_single_of_mk_eq hc hR,
    infiniteProductVec_eq_single_of_mk_eq hc' hR', lp.inner_single_left, lp.single_apply_self]
  exact tendsto_inner_sectorProductVec (Quotient.out c) hR hR'

/-- For strongly equivalent sequences $R \sim R'$, $|\langle \bigotimes_m r_m,
\bigotimes_m r'_m\rangle| = \prod_m |\langle r_m, r'_m\rangle|$. -/
theorem norm_inner_infiniteProductVec_of_strongEquiv {R R' : RecordSeq H}
    (h : StrongEquiv R R') :
    ‖⟪infiniteProductVec R, infiniteProductVec R'⟫‖ = infiniteOverlapProd R R' := by
  have htend := (tendsto_inner_infiniteProductVec_of_strongEquiv h).norm
  have heq : (fun N => ‖∏ m ∈ Finset.range N, ⟪R.vec m, R'.vec m⟫‖) =
      partialOverlapProd R R' := by ext N; exact norm_prod _ _
  rw [heq] at htend
  exact tendsto_nhds_unique htend (tendsto_partialOverlapProd R R')

/-- Infinite product vectors belonging to strongly inequivalent sequences are orthogonal. -/
theorem inner_infiniteProductVec_of_not_strongEquiv {R R' : RecordSeq H}
    (h : ¬ StrongEquiv R R') : ⟪infiniteProductVec R, infiniteProductVec R'⟫ = 0 := by
  classical
  let c : StrongEquivClass H := Quotient.mk (strongEquivSetoid H) R
  have hne : c ≠ Quotient.mk (strongEquivSetoid H) R' := fun heq => h (Quotient.exact heq)
  rw [infiniteProductVec_eq_single_of_mk_eq (c := c) rfl (strongEquiv_out R),
    lp.inner_single_left, infiniteProductVec_apply_of_ne R' hne, inner_zero_right]

/-! ### Sectors and Characterization as Coordinate Fibers -/

/-- The incomplete tensor product sector
$\mathcal{H}_R = \overline{\mathrm{span}}\{\bigotimes_m r'_m : R' \sim R\} \subset
\mathcal{H}_{\mathrm{reg}}^{\otimes \infty}$. -/
noncomputable def sectorSubspace (R : RecordSeq H) : Submodule ℂ (InfiniteTensorSpace H) :=
  (Submodule.span ℂ {Φ | ∃ R', StrongEquiv R' R ∧ infiniteProductVec R' = Φ}).topologicalClosure

theorem sectorSubspace_def (R : RecordSeq H) :
    sectorSubspace R =
      (Submodule.span ℂ
        {Φ | ∃ R', StrongEquiv R' R ∧ infiniteProductVec R' = Φ}).topologicalClosure := by
  unfold sectorSubspace; rfl

theorem isClosed_sectorSubspace (R : RecordSeq H) :
    IsClosed (sectorSubspace R : Set (InfiniteTensorSpace H)) :=
  Submodule.isClosed_topologicalClosure _

noncomputable instance instCompleteSpaceSectorSubspace (R : RecordSeq H) :
    CompleteSpace (sectorSubspace R) := (isClosed_sectorSubspace R).completeSpace_coe

theorem infiniteProductVec_mem_sectorSubspace_of_strongEquiv {R R' : RecordSeq H}
    (h : StrongEquiv R' R) : infiniteProductVec R' ∈ sectorSubspace R :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨R', h, rfl⟩)

theorem infiniteProductVec_mem_sectorSubspace (R : RecordSeq H) :
    infiniteProductVec R ∈ sectorSubspace R :=
  infiniteProductVec_mem_sectorSubspace_of_strongEquiv (strongEquiv_refl R)

theorem sectorSubspace_eq_of_strongEquiv {R R' : RecordSeq H} (h : StrongEquiv R R') :
    sectorSubspace R = sectorSubspace R' := by
  unfold sectorSubspace; congr 2; ext Φ; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨S, hS, hΦ⟩ => ⟨S, strongEquiv_trans hS h, hΦ⟩,
    fun ⟨S, hS, hΦ⟩ => ⟨S, strongEquiv_trans hS (strongEquiv_symm h), hΦ⟩⟩

private theorem span_iteratedVec_unit_eq_top {u₀ : H} (hu₀ : ‖u₀‖ = 1) (N : ℕ) :
    Submodule.span ℂ {x : IteratedRegister H N |
      ∃ v : ℕ → H, (∀ m, ‖v m‖ = 1) ∧ iteratedVec v N = x} = ⊤ := by
  induction N with
  | zero =>
    rw [eq_top_iff]; rintro x -
    rw [show x = x.toComplex • iteratedVec (fun _ => u₀) 0 from
      EmptyRegister.ext (by change x.toComplex = (x.toComplex • emptyUnit).toComplex; simp)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun _ => u₀, fun _ => hu₀, rfl⟩)
  | succ N ih =>
    let S : Submodule ℂ (IteratedRegister H (N + 1)) := Submodule.span ℂ
      {x : IteratedRegister H (N + 1) |
        ∃ v : ℕ → H, (∀ m, ‖v m‖ = 1) ∧ iteratedVec v (N + 1) = x}
    rw [eq_top_iff]; rintro z -; change z ∈ S
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ => exact S.add_mem hz₁ hz₂
    | tmul y w =>
      by_cases hw : w = 0
      · subst hw; change (y ⊗ₜ[ℂ] (0 : H) : IteratedRegister H (N + 1)) ∈ S
        rw [TensorProduct.tmul_zero]; exact S.zero_mem
      · have hnorm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
        let zc : ℂ := (‖w‖ : ℂ); let w₁ : H := zc⁻¹ • w
        have hzc : zc ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_ne
        have hw₁ : ‖w₁‖ = 1 := by
          dsimp [w₁, zc]; rw [norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg w), inv_mul_cancel₀ hnorm_ne]
        have hw_eq : w = zc • w₁ := by dsimp [w₁]; rw [smul_smul, mul_inv_cancel₀ hzc, one_smul]
        let g : IteratedRegister H N →ₗ[ℂ] IteratedRegister H (N + 1) :=
          (TensorProduct.mk ℂ (IteratedRegister H N) H).flip w₁
        rw [show (y ⊗ₜ[ℂ] w : IteratedRegister H (N + 1)) = zc • g y by
          change y ⊗ₜ[ℂ] w = zc • (y ⊗ₜ[ℂ] w₁); rw [hw_eq, TensorProduct.tmul_smul]]
        refine S.smul_mem zc (Submodule.span_induction ?_ ?_ ?_ ?_
          (by rw [ih]; trivial : y ∈ Submodule.span ℂ _))
        · rintro _ ⟨v, hv, rfl⟩
          refine Submodule.subset_span ⟨Function.update v N w₁, fun m => ?_, ?_⟩
          · by_cases hm : m = N
            · subst hm; simpa using hw₁
            · rw [Function.update_of_ne hm w₁ v, hv m]
          · rw [iteratedVec_succ, iteratedVec_congr fun m hm =>
              Function.update_of_ne (Nat.ne_of_lt hm) _ _]
            change iteratedVec v N ⊗ₜ[ℂ] Function.update v N w₁ N = iteratedVec v N ⊗ₜ[ℂ] w₁; simp
        · rw [map_zero]; exact S.zero_mem
        · intro a b _ _ ha hb; rw [map_add]; exact S.add_mem ha hb
        · intro c a _ ha; rw [map_smul]; exact S.smul_mem c ha

/-- Splice two record sequences at cutoff $N$: uses $R_1$ for $m < N$ and $R_2$ for $m \ge N$. -/
@[expose] def spliceRecordSeq (R₁ R₂ : RecordSeq H) (N : ℕ) : RecordSeq H where
  vec m := if m < N then R₁.vec m else R₂.vec m
  norm_vec m := by by_cases hm : m < N <;> simp [hm, R₁.norm_vec m, R₂.norm_vec m]

@[simp] theorem spliceRecordSeq_vec_of_lt (R₁ R₂ : RecordSeq H) {m N : ℕ} (hm : m < N) :
    (spliceRecordSeq R₁ R₂ N).vec m = R₁.vec m := by simp [spliceRecordSeq, hm]

@[simp] theorem spliceRecordSeq_vec_of_ge (R₁ R₂ : RecordSeq H) {m N : ℕ} (hm : N ≤ m) :
    (spliceRecordSeq R₁ R₂ N).vec m = R₂.vec m := by simp [spliceRecordSeq, not_lt.mpr hm]

@[simp] theorem spliceRecordSeq_zero (R₁ R₂ : RecordSeq H) : spliceRecordSeq R₁ R₂ 0 = R₂ := by
  cases R₂; simp [spliceRecordSeq]

@[simp] theorem spliceRecordSeq_self (R : RecordSeq H) (N : ℕ) : spliceRecordSeq R R N = R := by
  cases R; simp [spliceRecordSeq]

theorem strongEquiv_spliceRecordSeq (R₁ R₂ : RecordSeq H) (N : ℕ) :
    StrongEquiv (spliceRecordSeq R₁ R₂ N) R₂ := by
  rw [strongEquiv_iff]; refine summable_of_ne_finset_zero (s := Finset.range N) fun m hm => ?_
  rw [spliceRecordSeq_vec_of_ge R₁ R₂ (not_lt.mp (Finset.mem_range.not.mp hm)),
    inner_self_eq_norm_sq_to_K, R₂.norm_vec m]; simp

private def sectorFiber (c : StrongEquivClass H) : Submodule ℂ (InfiniteTensorSpace H) where
  carrier := {Φ | ∀ c' : StrongEquivClass H, c' ≠ c → Φ c' = 0}
  add_mem' {Φ Ψ} hΦ hΨ c' hc' := by rw [lp.coeFn_add, Pi.add_apply, hΦ c' hc', hΨ c' hc', add_zero]
  zero_mem' _ _ := by rw [lp.coeFn_zero, Pi.zero_apply]
  smul_mem' _ {Φ} hΦ c' hc' := by rw [lp.coeFn_smul, Pi.smul_apply, hΦ c' hc', smul_zero]

private theorem isClosed_sectorFiber (c : StrongEquivClass H) :
    IsClosed (sectorFiber c : Set (InfiniteTensorSpace H)) := by
  rw [show (sectorFiber c : Set (InfiniteTensorSpace H)) =
    ⋂ (c' : StrongEquivClass H) (_ : c' ≠ c), {Φ | Φ c' = 0} by ext Φ; simp [sectorFiber]]
  exact isClosed_iInter fun c' => isClosed_iInter fun _ =>
    isClosed_eq (lp.lipschitzWith_one_eval 2 c').continuous continuous_const

theorem single_mem_sectorSubspace (R : RecordSeq H) [DecidableEq (StrongEquivClass H)]
    (w : IncompleteSector (Quotient.out (Quotient.mk (strongEquivSetoid H) R))) :
    lp.single 2 (Quotient.mk (strongEquivSetoid H) R : StrongEquivClass H) w ∈
      sectorSubspace R := by
  let c : StrongEquivClass H := Quotient.mk (strongEquivSetoid H) R
  let R₀ := Quotient.out c
  have hR₀R : StrongEquiv R₀ R := Quotient.exact (Quotient.out_eq c)
  have hclosed : IsClosed {z : IncompleteSector R₀ | lp.single 2 c z ∈ sectorSubspace R} :=
    (isClosed_sectorSubspace R).preimage
      (lp.singleContinuousLinearMap ℂ (fun c' : StrongEquivClass H =>
        IncompleteSector (Quotient.out c')) 2 c).continuous
  have hcl := closure_minimal (s := ⋃ N : ℕ, Set.range (embedIterated R₀ N)) ?_ hclosed
  · rw [(dense_iUnion_range_embedIterated R₀).closure_eq] at hcl; exact hcl (Set.mem_univ w)
  · intro z hz; simp only [Set.mem_iUnion, Set.mem_range] at hz; rcases hz with ⟨N, x, rfl⟩
    refine Submodule.span_induction (p := fun y _ =>
      lp.single 2 c (embedIterated R₀ N y) ∈ sectorSubspace R) ?_ ?_ ?_ ?_
      (by rw [span_iteratedVec_unit_eq_top (R₀.norm_vec 0) N]; trivial : x ∈ Submodule.span ℂ _)
    · rintro _ ⟨v, hv, rfl⟩
      let S : RecordSeq H := ⟨v, hv⟩; let R' := spliceRecordSeq S R₀ N
      have hR'R₀ : StrongEquiv R' R₀ := strongEquiv_spliceRecordSeq S R₀ N
      have hR'R : StrongEquiv R' R := strongEquiv_trans hR'R₀ hR₀R
      have hsec : sectorProductVec R₀ hR'R₀ = embedIterated R₀ N (iteratedVec v N) := by
        rw [sectorProductVec_eq_embedIterated_of_forall_ge R₀ hR'R₀
          (fun m hm => spliceRecordSeq_vec_of_ge S R₀ hm)]
        exact congrArg (embedIterated R₀ N)
          (iteratedVec_congr fun m hm => spliceRecordSeq_vec_of_lt S R₀ hm)
      rw [← hsec, ← infiniteProductVec_eq_single_of_mk_eq (Quotient.sound hR'R) hR'R₀]
      exact infiniteProductVec_mem_sectorSubspace_of_strongEquiv hR'R
    · rw [map_zero, lp.single_zero]; exact (sectorSubspace R).zero_mem
    · intro a b _ _ ha hb; rw [map_add, lp.single_add]; exact (sectorSubspace R).add_mem ha hb
    · intro z a _ ha; rw [map_smul, lp.single_smul]; exact (sectorSubspace R).smul_mem z ha

/-- A vector $\Phi \in \mathcal{H}_{\mathrm{reg}}^{\otimes \infty}$ belongs to `sectorSubspace R`
if and only if all of its strong-equivalence coordinates outside `⟦R⟧` vanish. -/
theorem mem_sectorSubspace_iff (R : RecordSeq H) (Φ : InfiniteTensorSpace H) :
    Φ ∈ sectorSubspace R ↔
      ∀ c : StrongEquivClass H, c ≠ Quotient.mk (strongEquivSetoid H) R → Φ c = 0 := by
  classical
  let c₀ : StrongEquivClass H := Quotient.mk (strongEquivSetoid H) R
  refine ⟨fun hΦ => ?_, fun hΦ => ?_⟩
  · refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_sectorFiber c₀) hΦ
    rw [Submodule.span_le]; rintro _ ⟨R', hR', rfl⟩ c hc
    exact infiniteProductVec_apply_of_ne R' ((Quotient.sound hR' : _ = c₀).symm ▸ hc)
  · rw [show Φ = lp.single 2 c₀ (Φ c₀) from by
      apply lp.ext; funext c
      rw [lp.single_apply]; by_cases hc : c = c₀
      · subst hc; rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hc, hΦ c hc]]
    exact single_mem_sectorSubspace R (Φ c₀)

/-- Sectors of strongly inequivalent record sequences are mutually orthogonal. -/
theorem sectorSubspace_orthogonal_of_not_strongEquiv {R R' : RecordSeq H}
    (h : ¬ StrongEquiv R R') ⦃Φ Ψ : InfiniteTensorSpace H⦄
    (hΦ : Φ ∈ sectorSubspace R) (hΨ : Ψ ∈ sectorSubspace R') : ⟪Φ, Ψ⟫ = 0 := by
  rw [lp.inner_eq_tsum]
  have hzero : ∀ c : StrongEquivClass H, ⟪Φ c, Ψ c⟫ = 0 := fun c => by
    by_cases hc : c = Quotient.mk (strongEquivSetoid H) R
    · rw [(mem_sectorSubspace_iff R' Ψ).mp hΨ c (fun heq => h (Quotient.exact (hc.symm.trans heq))),
        inner_zero_right]
    · rw [(mem_sectorSubspace_iff R Φ).mp hΦ c hc, inner_zero_left]
  simp only [hzero, tsum_zero]

/-- If $R \not\sim_w R'$, then $\mathcal{H}_{R^\theta} \perp \mathcal{H}_{(R')^{\theta'}}$ for
every choice of per-register phases. -/
theorem sectorSubspace_orthogonal_of_not_weakEquiv {R R' : RecordSeq H}
    (h : ¬ WeakEquiv R R') (θ θ' : ℕ → ℝ) ⦃Φ Ψ : InfiniteTensorSpace H⦄
    (hΦ : Φ ∈ sectorSubspace (R.phaseShift θ))
    (hΨ : Ψ ∈ sectorSubspace (R'.phaseShift θ')) : ⟪Φ, Ψ⟫ = 0 :=
  sectorSubspace_orthogonal_of_not_strongEquiv
    (fun hs => h ((weakEquiv_phaseShift_iff θ θ' R R').mp hs.weakEquiv)) hΦ hΨ

end InfiniteTensorProduct
end Papers.arxiv_2609_37375
