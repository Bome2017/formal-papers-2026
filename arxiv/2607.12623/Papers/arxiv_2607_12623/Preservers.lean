module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqi Fan, Xiaofei Qi, Jinchuan Hou,
   "Algebraic Maximal Numerical Range and its preservers of Triple Products on $C^*$-Algebras",
   arXiv:2607.12623, https://arxiv.org/abs/2607.12623. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Prime
public import PaperLib.Analysis.VonNeumannAlgebra.TypeOneSummand
public import Papers.arxiv_2607_12623.Multiplicative

/-!
# Classification of Triple-Product $V_0$-Preservers on Operator Algebras

This module establishes the main characterization theorems (Theorems 3.3, 3.4, and Corollary) of
Section 3 of Fan, Qi, and Hou, together with concrete non-vacuity and sharpness witnesses:

1. **Von Neumann algebras without Type $\mathrm{I}_1$ central summands (Theorem 3.3)**: for
   concrete von Neumann algebras $M \subseteq \mathcal{B}(H_1)$ and
   $N \subseteq \mathcal{B}(H_2)$ where $M$ has no Type $\mathrm{I}_1$ central summand, a
   surjective map $\Phi : M \to N$ satisfies $V_0(\Phi(a)\Phi(b)\Phi(c)) = V_0(abc)$ for all
   $a, b, c \in M$ if and only if there exist a central element $u \in Z(N)$ with $u^3 = 1$ and
   a unital $*$-isomorphism $\Psi : M \simeq_{\star} N$ such that $\Phi(a) = u \Psi(a)$ for all
   $a \in M$.
2. **Prime real-rank-zero $C^*$-algebras (Theorem 3.4)**: for unital prime complex $C^*$-algebras
   $A$ and $B$ where $A$ has real rank zero (covering both noncommutative prime algebras via
   Martindale additivity and $1$-dimensional $\mathbb{C} \cdot 1$), a surjective map
   $\Phi : A \to B$ preserves $V_0$ of triple products if and only if $\Phi = \varepsilon \Psi$
   for a scalar $\varepsilon \in \mathbb{C}$ with $\varepsilon^3 = 1$ and a unital
   $*$-isomorphism $\Psi : A \simeq_{\star} B$.
3. **Factor von Neumann algebras (Corollary)**: for concrete factor von Neumann algebras $M$ and
   $N$, a surjective map $\Phi : M \to N$ preserves $V_0$ of triple products if and only if
   $\Phi = \varepsilon \Psi$ for a scalar $\varepsilon \in \mathbb{C}$ with $\varepsilon^3 = 1$
   and a unital $*$-isomorphism $\Psi : M \simeq_{\star} N$.
4. **Intended-domain witnesses**: explicit checks on the factor
   `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`, the genuinely non-factor block-diagonal
   algebra `VonNeumannAlgebra.blockTwoByTwo` on `EuclideanSpace ℂ (Fin 4)` (having no Type
   $\mathrm{I}_1$ central summands and admitting a non-scalar central cube root of unity),
   `CStarMatrix (Fin 2) (Fin 2) ℂ`, `ℂ`, and `⊤ : VonNeumannAlgebra ℂ`.

## Main declarations

* `VonNeumannAlgebra.triple_preserver_iff`: Theorem 3.3.
* `CStarAlgebra.prime_realRankZero_triple_preserver_iff`: Theorem 3.4.
* `VonNeumannAlgebra.factor_triple_preserver_iff`: Corollary for factor von Neumann algebras.
* `VonNeumannAlgebra.blockProjLeft`,
  `VonNeumannAlgebra.blockProjLeft_apply`,
  `VonNeumannAlgebra.blockTwoByTwo`,
  `VonNeumannAlgebra.not_isFactor_blockTwoByTwo`,
  `VonNeumannAlgebra.not_hasTypeIOneCentralSummand_blockTwoByTwo`,
  `VonNeumannAlgebra.triple_preserver_witness_nonfactor_blockTwoByTwo`,
  `VonNeumannAlgebra.triple_preserver_witness_top_euclideanSpace_two`,
  `VonNeumannAlgebra.factor_triple_preserver_witness_top_complex`,
  `CStarAlgebra.prime_realRankZero_triple_preserver_witness_cstarMatrix_two`,
  `CStarAlgebra.prime_realRankZero_triple_preserver_witness_complex`: concrete intended-domain
  witnesses.

## Source correspondence

Formalization of Section 3 (Theorems 3.3–3.4 and Corollary) of Yongqi Fan, Xiaofei Qi, and
Jinchuan Hou, *Algebraic Maximal Numerical Range and its preservers of Triple Products on
$C^*$-Algebras* (`arXiv:2607.12623`
`Algebraic_Maximal_Numerical_Range__and_preservers_on_Triple_Products_on_C_-Algebras.tex`,
arXiv:2607.12623):

* Theorem 3.3 (`\label{thm3.3}`, lines 1097–1434): `VonNeumannAlgebra.triple_preserver_iff`.
* Theorem 3.4 (`\label{thm3.4}`, lines 1438–1491):
  `CStarAlgebra.prime_realRankZero_triple_preserver_iff`.
* Corollary (lines 1496–1507): `VonNeumannAlgebra.factor_triple_preserver_iff`.
-/

@[expose] public section

open Filter Topology TauCeti
open scoped CStarAlgebra ComplexOrder Pointwise InnerProductSpace

namespace Papers.arxiv_2607_12623

/-! ### Theorem 3.3: Von Neumann Algebras Without Type I₁ Central Summands -/

private noncomputable def omegaThree : ℂ :=
  ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

private lemma omegaThree_pow_three : omegaThree ^ 3 = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [omegaThree, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.one_re]
    ring_nf
    rw [hsq]
    norm_num
  · simp only [omegaThree, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.one_im]
    ring_nf
    rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hsq]
    ring

private lemma omegaThree_ne_one : omegaThree ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [omegaThree, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re] at hre
  norm_num at hre

namespace VonNeumannAlgebra

open _root_.VonNeumannAlgebra

section TheoremThreeThree

private lemma nontrivial_hilbert_of_nontrivial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} [Nontrivial M] :
    Nontrivial H := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hsubM : Subsingleton M := ⟨fun x y ↦ Subtype.ext (ContinuousLinearMap.ext fun v ↦
    Subsingleton.elim _ _)⟩
  exact false_of_nontrivial_of_subsingleton M

private lemma starNormal_of_mem_center {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N : VonNeumannAlgebra H} {v : N}
    (hv : v ∈ Subalgebra.center ℂ N) : IsStarNormal (v : H →L[ℂ] H) :=
  ⟨congrArg Subtype.val (Subalgebra.mem_center_iff.mp hv (star v))⟩

private lemma maxState_proj_apply_eq_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a q : A} {f : WeakDual ℂ A}
    (hf_max : f ∈ CStarAlgebra.maxStateSet a) (hq_proj : IsStarProjection q) (hq_ne : q ≠ 0)
    (haq : a * q = a) (ha_ne : a ≠ 0) :
    f q = 1 := by
  have hf_state : f ∈ stateSpace A :=
    (CStarAlgebra.mem_maxStateSet_iff_mem_stateSpace.mp hf_max).1
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  have hconj_eq : star q * (star a * a) * q = star a * a := by
    have hq_star_a : q * star a = star a := by
      calc q * star a = star q * star a := by rw [hq_proj.isSelfAdjoint.star_eq]
        _ = star (a * q) := (star_mul a q).symm
        _ = star a := by rw [haq]
    rw [hq_proj.isSelfAdjoint.star_eq]
    calc q * (star a * a) * q = (q * star a) * (a * q) := by simp only [mul_assoc]
      _ = star a * a := by rw [hq_star_a, haq]
  have hle_alg : star a * a ≤ (‖a‖ ^ 2 : ℝ) • q := by
    have hconj := CStarAlgebra.star_left_conjugate_le_norm_smul q (star a * a)
      (star_mul_self_nonneg a).isSelfAdjoint
    rw [hconj_eq, hq_proj.isSelfAdjoint.star_eq, hq_proj.isIdempotentElem.eq,
      CStarRing.norm_star_mul_self, ← sq] at hconj
    exact hconj
  have hdiff_nn : 0 ≤ (‖a‖ ^ 2 : ℝ) • q - star a * a := sub_nonneg.mpr hle_alg
  have hdiff_map_nn : (0 : ℂ) ≤ f ((‖a‖ ^ 2 : ℝ) • q - star a * a) :=
    map_nonneg_of_mem_stateSpace hf_state hdiff_nn
  have hdiff_val : f ((‖a‖ ^ 2 : ℝ) • q - star a * a) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * f q - ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    have hmax : f (star a * a) = ((‖a‖ ^ 2 : ℝ) : ℂ) := hf_max.2
    rw [← WeakDual.toStrongDual_apply, map_sub, ← Complex.coe_smul, map_smul,
      WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, smul_eq_mul, hmax]
  rw [hdiff_val] at hdiff_map_nn
  have hfq_nn : (0 : ℂ) ≤ f q := map_nonneg_of_mem_stateSpace hf_state hq_proj.nonneg
  have hfq_im : (f q).im = 0 := (Complex.nonneg_iff.mp hfq_nn).2.symm
  have hfq_re_le : (f q).re ≤ 1 := by
    have hnorm_fq : ‖f q‖ ≤ 1 :=
      (norm_apply_le_of_mem_stateSpace hf_state q).trans_eq (by
        have hsq : ‖q‖ ^ 2 = ‖q‖ := by
          rw [sq, ← CStarRing.norm_star_mul_self, hq_proj.isSelfAdjoint.star_eq,
            hq_proj.isIdempotentElem.eq]
        have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
        nlinarith)
    exact (Complex.re_le_norm _).trans hnorm_fq
  have hfq_re_ge : 1 ≤ (f q).re := by
    have hfq_eq_re : f q = ((f q).re : ℂ) := Complex.ext rfl hfq_im
    have hle_re := (Complex.nonneg_iff.mp hdiff_map_nn).1
    rw [hfq_eq_re, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
      sub_nonneg] at hle_re
    have hsq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos ha_norm_pos
    nlinarith
  exact Complex.ext (le_antisymm hfq_re_le hfq_re_ge) hfq_im

private lemma cube_eq_one_of_central_proj_algMaxNumericalRange_eq_singleton_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {N : VonNeumannAlgebra H}
    [Nontrivial N] {v : N} (hv_center : v ∈ Subalgebra.center ℂ N) (hv_unit : IsUnit v)
    (hv_proj : ∀ q : N, q ∈ Subalgebra.center ℂ N → IsStarProjection q → q ≠ 0 →
      CStarAlgebra.algMaxNumericalRange (v * q) = {1}) :
    v = 1 := by
  have _ : Nontrivial H := nontrivial_hilbert_of_nontrivial (M := N)
  by_contra hv1
  let vN : H →L[ℂ] H := (v : H →L[ℂ] H)
  have _ : IsStarNormal vN := starNormal_of_mem_center hv_center
  have hvN_ne1 : vN ≠ 1 := fun h ↦ hv1 (Subtype.ext h)
  have hspec_not_sub : ¬ (spectrum ℂ vN ⊆ ({1} : Set ℂ)) := fun hsub ↦ by
    have hvN_eq := CFC.eq_algebraMap_of_spectrum_subset_singleton vN (1 : ℂ) hsub
    rw [map_one] at hvN_eq
    exact hvN_ne1 hvN_eq
  rw [Set.not_subset] at hspec_not_sub
  obtain ⟨lam, hlam_spec, hlam_ne1⟩ := hspec_not_sub
  have hvN_unit : IsUnit vN := hv_unit.map N.toStarSubalgebra.subtype
  have h0_not : (0 : ℂ) ∉ spectrum ℂ vN := by
    rw [spectrum.mem_iff, not_not, map_zero, zero_sub]
    exact hvN_unit.neg
  have hlam_ne0 : lam ≠ 0 := fun h0 ↦ h0_not (h0 ▸ hlam_spec)
  let r : ℝ := (1 / 2) * min ‖lam‖ ‖lam - 1‖
  have hr_pos : 0 < r := by
    dsimp only [r]
    exact mul_pos (by positivity) (lt_min (norm_pos_iff.mpr hlam_ne0)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hlam_ne1)))
  have hr_lt : r < ‖lam - 1‖ := by
    have hmin : min ‖lam‖ ‖lam - 1‖ ≤ ‖lam - 1‖ := min_le_right _ _
    have hpos1 : 0 < ‖lam - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hlam_ne1)
    dsimp only [r]
    linarith
  let U : Set (spectrum ℂ vN) := {z : spectrum ℂ vN | dist (z : ℂ) lam < r}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_dist.comp (continuous_subtype_val.prodMk continuous_const))
      continuous_const
  have hU_ne : U.Nonempty := ⟨⟨lam, hlam_spec⟩, by simpa [U] using hr_pos⟩
  let q₀ : H →L[ℂ] H := vN.spectralPVM.proj U hU_open.measurableSet
  have hq₀_ne : q₀ ≠ 0 := vN.spectralPVM_proj_ne_zero hU_open hU_ne
  have hq₀_proj : IsStarProjection q₀ :=
    vN.spectralPVM.isStarProjection_proj U hU_open.measurableSet
  have hq₀_N : q₀ ∈ N := by
    rw [← N.commutant_commutant, mem_commutant_iff]
    intro y hy
    have hcomm_vN : Commute y vN := (mem_commutant_iff.mp hy vN v.2).symm
    exact ((vN.forall_commute_spectralPVM_proj_iff y).mpr hcomm_vN U hU_open.measurableSet).eq
  let q : N := ⟨q₀, hq₀_N⟩
  have hq_ne : q ≠ 0 := fun h0 ↦ hq₀_ne (congrArg Subtype.val h0)
  have hq_proj : IsStarProjection q :=
    ⟨Subtype.ext hq₀_proj.isIdempotentElem.eq, Subtype.ext hq₀_proj.isSelfAdjoint.star_eq⟩
  have hq_center : q ∈ Subalgebra.center ℂ N := by
    refine Subalgebra.mem_center_iff.mpr fun y ↦ Subtype.ext ?_
    have hcomm_vN : Commute (y : H →L[ℂ] H) vN := by
      change (y : H →L[ℂ] H) * vN = vN * (y : H →L[ℂ] H)
      exact congrArg Subtype.val (Subalgebra.mem_center_iff.mp hv_center y)
    exact ((vN.forall_commute_spectralPVM_proj_iff (y : H →L[ℂ] H)).mpr hcomm_vN U
      hU_open.measurableSet).eq
  have hV0_vq : CStarAlgebra.algMaxNumericalRange (v * q) = {1} :=
    hv_proj q hq_center hq_proj hq_ne
  have hnorm_diff : ‖(v - lam • (1 : N)) * q‖ ≤ r := by
    have hcoe : (((v - lam • (1 : N)) * q : N) : H →L[ℂ] H) =
        (vN - lam • (1 : H →L[ℂ] H)) * q₀ := rfl
    change ‖(((v - lam • (1 : N)) * q : N) : H →L[ℂ] H)‖ ≤ r
    rw [hcoe]
    let idFun : BoundedBorelFunction (spectrum ℂ vN) :=
      BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ vN))
    let lamFun : BoundedBorelFunction (spectrum ℂ vN) :=
      lam • (1 : BoundedBorelFunction (spectrum ℂ vN))
    let indFun : BoundedBorelFunction (spectrum ℂ vN) :=
      BoundedBorelFunction.indicator U hU_open.measurableSet 1
    have hbc_eq : (vN - lam • (1 : H →L[ℂ] H)) * q₀ =
        vN.borelCalculus ((idFun - lamFun) * indFun) := by
      rw [map_mul, map_sub, map_smul, map_one, vN.borelCalculus_restrict_id,
        vN.borelCalculus_indicator]
    rw [hbc_eq]
    refine vN.norm_borelCalculus_le hr_pos.le fun z ↦ ?_
    rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.sub_apply,
      BoundedBorelFunction.smul_apply, BoundedBorelFunction.one_apply,
      BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
      ContinuousMap.id_apply, BoundedBorelFunction.coe_indicator]
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz, BoundedBorelFunction.one_apply, mul_one, mul_one]
      have hzd : dist (z : ℂ) lam < r := hz
      rw [Complex.dist_eq] at hzd
      exact hzd.le
    · rw [Set.indicator_of_notMem hz, mul_zero, norm_zero]
      exact hr_pos.le
  have hvq_ne0 : v * q ≠ 0 := by
    intro h0
    apply hq_ne
    calc q = (Ring.inverse v * v) * q := by rw [Ring.inverse_mul_cancel v hv_unit, one_mul]
      _ = Ring.inverse v * (v * q) := by rw [mul_assoc]
      _ = 0 := by rw [h0, mul_zero]
  have h1_mem : (1 : ℂ) ∈ CStarAlgebra.algMaxNumericalRange (v * q) := by
    rw [hV0_vq]; rfl
  obtain ⟨f, hf_max, hfvq_eq⟩ := CStarAlgebra.mem_algMaxNumericalRange_iff.mp h1_mem
  have hvqq : (v * q) * q = v * q := by rw [mul_assoc, hq_proj.isIdempotentElem.eq]
  have hfq_one : f q = 1 :=
    @maxState_proj_apply_eq_one N _ (CStarAlgebra.spectralOrder N)
      (CStarAlgebra.spectralOrderedRing N) (v * q) q f hf_max hq_proj hq_ne hvqq hvq_ne0
  have h1_sub_lam : ‖1 - lam‖ ≤ r := by
    have hdiff_val' : f ((v - lam • (1 : N)) * q) = 1 - lam := by
      have hmul : (v - lam • (1 : N)) * q = v * q - lam • q := by
        rw [sub_mul, smul_mul_assoc, one_mul]
      rw [hmul, ← WeakDual.toStrongDual_apply, map_sub, map_smul, WeakDual.toStrongDual_apply,
        WeakDual.toStrongDual_apply, hfvq_eq, hfq_one, smul_eq_mul, mul_one]
    calc ‖1 - lam‖ = ‖f ((v - lam • (1 : N)) * q)‖ := by rw [hdiff_val']
      _ ≤ ‖(v - lam • (1 : N)) * q‖ :=
          NormedSpace.norm_apply_le_of_mem_algStateSpace hf_max.1 _
      _ ≤ r := hnorm_diff
  have hrev : ‖1 - lam‖ = ‖lam - 1‖ := norm_sub_rev 1 lam
  linarith

private lemma algMaxNumericalRange_eq_empty_of_subsingleton {A : Type*} [CStarAlgebra A]
    [Subsingleton A] (a : A) : CStarAlgebra.algMaxNumericalRange a = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨f, hf, _⟩
  have hf1 : f 1 = 1 := (NormedSpace.mem_algStateSpace_iff.mp hf.1).2
  have hf0 : f 0 = 0 := map_zero (WeakDual.toStrongDual f)
  rw [Subsingleton.elim (1 : A) 0, hf0] at hf1
  exact zero_ne_one hf1

private def starAlgEquivOfSubsingleton {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [Subsingleton A] [Subsingleton B] : A ≃⋆ₐ[ℂ] B where
  toFun := fun _ ↦ 0
  invFun := fun _ ↦ 0
  left_inv := fun _ ↦ Subsingleton.elim _ _
  right_inv := fun _ ↦ Subsingleton.elim _ _
  map_mul' := fun _ _ ↦ Subsingleton.elim _ _
  map_add' := fun _ _ ↦ Subsingleton.elim _ _
  map_smul' := fun _ _ ↦ Subsingleton.elim _ _
  map_star' := fun _ ↦ Subsingleton.elim _ _

/-- Let $M \subseteq \mathcal{B}(H_1)$ and $N \subseteq \mathcal{B}(H_2)$ be concrete von Neumann
algebras such that $M$ has no Type $\mathrm{I}_1$ central summands, and let $\Phi : M \to N$ be a
surjective map. Then
$$V_0(\Phi(a)\Phi(b)\Phi(c)) = V_0(abc) \quad \text{for all } a, b, c \in M$$
if and only if there exist a central element $u \in Z(N)$ with $u^3 = 1$ and a unital
$*$-isomorphism $\Psi : M \simeq_{\star} N$ such that $\Phi(a) = u \Psi(a)$ for all $a \in M$. -/
theorem triple_preserver_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (hM : ¬ M.HasTypeIOneCentralSummand)
    {Φ : M → N} (hsurj : Function.Surjective Φ) :
    (∀ a b c : M,
      CStarAlgebra.algMaxNumericalRange (Φ a * Φ b * Φ c) =
        CStarAlgebra.algMaxNumericalRange (a * b * c)) ↔
      ∃ u ∈ Subalgebra.center ℂ N, u ^ 3 = 1 ∧
        ∃ Ψ : M ≃⋆ₐ[ℂ] N, ∀ a : M, Φ a = u * Ψ a := by
  rcases subsingleton_or_nontrivial M with hsubM | hntM
  · have hsubN : Subsingleton N := ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := hsurj x
      obtain ⟨b, rfl⟩ := hsurj y
      rw [Subsingleton.elim a b]⟩
    refine ⟨fun _ ↦ ⟨1, one_mem (Subalgebra.center ℂ N), one_pow 3, starAlgEquivOfSubsingleton,
      fun a ↦ Subsingleton.elim _ _⟩, fun _ a b c ↦ ?_⟩
    rw [algMaxNumericalRange_eq_empty_of_subsingleton,
      algMaxNumericalRange_eq_empty_of_subsingleton]
  refine ⟨fun hV0 ↦ ?_, fun ⟨u, hu_center, hu3, Ψ, hΦ⟩ a b c ↦ ?_⟩
  · have _ : Nontrivial N := by
      by_contra hsubN
      rw [not_nontrivial_iff_subsingleton] at hsubN
      have h1M : CStarAlgebra.algMaxNumericalRange ((1 : M) * 1 * 1) = {1} := by
        rw [mul_one, mul_one, CStarAlgebra.algMaxNumericalRange_one]
      have h1N : CStarAlgebra.algMaxNumericalRange (Φ 1 * Φ 1 * Φ 1) = ∅ :=
        algMaxNumericalRange_eq_empty_of_subsingleton _
      have heq := (hV0 1 1 1).trans h1M
      rw [h1N] at heq
      exact Set.singleton_ne_empty 1 heq.symm
    obtain ⟨_, hu_center, hu_unit, hΨ_bij, hΨ1, hΨ_mul⟩ :=
      CStarAlgebra.triple_preserver_bijective_mul hsurj hV0
    let u : N := Φ 1
    let Ψ₀ : M → N := fun a ↦ Ring.inverse (Φ 1) * Φ a
    have hΨ₀_bij : Function.Bijective Ψ₀ := hΨ_bij
    have hΨ₀1 : Ψ₀ 1 = 1 := hΨ1
    have hΨ₀_mul : ∀ a b : M, Ψ₀ (a * b) = Ψ₀ a * Ψ₀ b := hΨ_mul
    have hΦ_eq : ∀ a : M, Φ a = u * Ψ₀ a := fun a ↦ by
      dsimp only [Ψ₀, u]
      rw [← mul_assoc, Ring.mul_inverse_cancel (Φ 1) hu_unit, one_mul]
    have hΨ₀_zero : Ψ₀ 0 = 0 := by
      obtain ⟨z, hz⟩ := hΨ₀_bij.2 0
      calc Ψ₀ 0 = Ψ₀ (0 * z) := by rw [zero_mul]
        _ = Ψ₀ 0 * Ψ₀ z := hΨ₀_mul 0 z
        _ = Ψ₀ 0 * 0 := by rw [hz]
        _ = 0 := mul_zero _
    let v : N := u ^ 3
    have hv_center : v ∈ Subalgebra.center ℂ N :=
      Subalgebra.pow_mem (Subalgebra.center ℂ N) hu_center 3
    have hv_unit : IsUnit v := hu_unit.pow 3
    have hv_proj : ∀ q : N, q ∈ Subalgebra.center ℂ N → IsStarProjection q → q ≠ 0 →
        CStarAlgebra.algMaxNumericalRange (v * q) = {1} := by
      intro q hq_center hq_proj hq_ne
      obtain ⟨p, hpq⟩ := hΨ₀_bij.2 q
      have hp_ne : p ≠ 0 := fun hp0 ↦ by
        rw [hp0, hΨ₀_zero] at hpq
        exact hq_ne hpq.symm
      have hp_center : p ∈ Subalgebra.center ℂ M :=
        (CStarAlgebra.center_mem_iff_of_bijective_mul hΨ₀_bij hΨ₀_mul p).mp (hpq ▸ hq_center)
      have hp_idem : IsIdempotentElem p := hΨ₀_bij.1 (by
        rw [hΨ₀_mul, hpq, hq_proj.isIdempotentElem.eq])
      have hp_proj : IsStarProjection p :=
        CStarAlgebra.isStarProjection_of_isIdempotentElem_mem_center hp_center hp_idem
      have hprod_eq : Φ p * Φ p * Φ p = v * q := by
        calc Φ p * Φ p * Φ p = (u * Ψ₀ p) * (u * Ψ₀ p) * (u * Ψ₀ p) := by
              rw [hΦ_eq p]
          _ = (u * q) * (u * q) * (u * q) := by rw [hpq]
          _ = (u * u * u) * (q * q * q) := by
              have hcomm : q * u = u * q := Subalgebra.mem_center_iff.mp hu_center q
              calc (u * q) * (u * q) * (u * q)
                  = u * (q * u) * q * (u * q) := by simp only [mul_assoc]
                _ = u * (u * q) * q * (u * q) := by rw [hcomm]
                _ = u * u * ((q * q) * u) * q := by simp only [mul_assoc]
                _ = u * u * (q * u) * q := by rw [hq_proj.isIdempotentElem.eq]
                _ = u * u * (u * q) * q := by rw [hcomm]
                _ = (u * u * u) * (q * q * q) := by
                    rw [hq_proj.isIdempotentElem.eq]; simp only [mul_assoc]
          _ = v * q := by
              rw [hq_proj.isIdempotentElem.eq, mul_assoc, hq_proj.isIdempotentElem.eq]
              simp [v, pow_succ', mul_assoc]
      calc CStarAlgebra.algMaxNumericalRange (v * q)
          = CStarAlgebra.algMaxNumericalRange (Φ p * Φ p * Φ p) := by rw [hprod_eq]
        _ = CStarAlgebra.algMaxNumericalRange (p * p * p) := hV0 p p p
        _ = CStarAlgebra.algMaxNumericalRange p := by
            rw [hp_proj.isIdempotentElem.eq, hp_proj.isIdempotentElem.eq]
        _ = {1} := CStarAlgebra.algMaxNumericalRange_of_isStarProjection hp_proj hp_ne
    have hv1 : v = 1 :=
      cube_eq_one_of_central_proj_algMaxNumericalRange_eq_singleton_one hv_center hv_unit hv_proj
    have hΨ_V0 : ∀ a : M,
        CStarAlgebra.algMaxNumericalRange (Ψ₀ a) = CStarAlgebra.algMaxNumericalRange a := by
      intro a
      have hprod : Φ a * Φ 1 * Φ 1 = Ψ₀ a := by
        calc Φ a * Φ 1 * Φ 1 = (u * Ψ₀ a) * (u * 1) * (u * 1) := by
              rw [hΦ_eq a, hΦ_eq 1, hΨ₀1]
          _ = u * (Ψ₀ a * u) * u := by simp only [mul_one, mul_assoc]
          _ = u * (u * Ψ₀ a) * u := by
              rw [Subalgebra.mem_center_iff.mp hu_center (Ψ₀ a)]
          _ = u ^ 3 * Ψ₀ a := by
              have hcomm : Ψ₀ a * u = u * Ψ₀ a :=
                Subalgebra.mem_center_iff.mp hu_center (Ψ₀ a)
              calc u * (u * Ψ₀ a) * u = u * u * (Ψ₀ a * u) := by simp only [mul_assoc]
                _ = u * u * (u * Ψ₀ a) := by rw [hcomm]
                _ = u ^ 3 * Ψ₀ a := by simp [pow_succ', mul_assoc]
          _ = Ψ₀ a := by change v * Ψ₀ a = _; rw [hv1, one_mul]
      calc CStarAlgebra.algMaxNumericalRange (Ψ₀ a)
          = CStarAlgebra.algMaxNumericalRange (Φ a * Φ 1 * Φ 1) := by rw [hprod]
        _ = CStarAlgebra.algMaxNumericalRange (a * 1 * 1) := hV0 a 1 1
        _ = CStarAlgebra.algMaxNumericalRange a := by simp
    have hΨ_add : ∀ a b : M, Ψ₀ (a + b) = Ψ₀ a + Ψ₀ b :=
      map_add_of_bijective_mul_of_not_hasTypeIOneCentralSummand hM Ψ₀ hΨ₀_bij hΨ₀_mul
    let Ψ : M ≃⋆ₐ[ℂ] N :=
      CStarAlgebra.starAlgEquivOfBijectiveMulAddMaxRange M.hasRealRankZero hΨ₀_bij hΨ₀1
        hΨ_add hΨ₀_mul hΨ_V0
    exact ⟨u, hu_center, hv1, Ψ, hΦ_eq⟩
  · have hprod : Φ a * Φ b * Φ c = Ψ (a * b * c) := by
      have hcomm1 : Ψ a * u = u * Ψ a := Subalgebra.mem_center_iff.mp hu_center (Ψ a)
      have hcomm2 : (Ψ a * Ψ b) * u = u * (Ψ a * Ψ b) :=
        Subalgebra.mem_center_iff.mp hu_center (Ψ a * Ψ b)
      calc Φ a * Φ b * Φ c
          = (u * Ψ a) * (u * Ψ b) * (u * Ψ c) := by rw [hΦ a, hΦ b, hΦ c]
        _ = u * (Ψ a * u) * Ψ b * u * Ψ c := by simp only [mul_assoc]
        _ = u * (u * Ψ a) * Ψ b * u * Ψ c := by rw [hcomm1]
        _ = u * u * ((Ψ a * Ψ b) * u) * Ψ c := by simp only [mul_assoc]
        _ = u * u * (u * (Ψ a * Ψ b)) * Ψ c := by rw [hcomm2]
        _ = u ^ 3 * (Ψ a * Ψ b * Ψ c) := by simp [pow_succ', mul_assoc]
        _ = Ψ (a * b * c) := by rw [hu3, one_mul, map_mul, map_mul]
    rw [hprod, CStarAlgebra.algMaxNumericalRange_starAlgEquiv]

end TheoremThreeThree

end VonNeumannAlgebra

/-! ### Theorem 3.4 and Corollary: Prime Real-Rank-Zero $C^*$-Algebras and Factors -/

namespace CStarAlgebra

open _root_.CStarAlgebra

section TheoremThreeFour

/-- Let `A` and `B` be unital prime complex $C^*$-algebras such that `A` has real rank zero
(`HasRealRankZero A`), and let `Φ : A → B` be a surjective map. Then
$$V_0(\Phi(a)\Phi(b)\Phi(c)) = V_0(abc) \quad \text{for all } a, b, c \in A$$
if and only if there exist a scalar $\varepsilon \in \mathbb{C}$ with $\varepsilon^3 = 1$ and a
unital $*$-isomorphism $\Psi : A \simeq_{\star} B$ such that $\Phi(a) = \varepsilon \Psi(a)$ for
all $a \in A$. -/
theorem prime_realRankZero_triple_preserver_iff {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [IsPrimeRing A] [IsPrimeRing B] (hA : HasRealRankZero A) {Φ : A → B}
    (hsurj : Function.Surjective Φ) :
    (∀ a b c : A, algMaxNumericalRange (Φ a * Φ b * Φ c) = algMaxNumericalRange (a * b * c)) ↔
      ∃ ε : ℂ, ε ^ 3 = 1 ∧ ∃ Ψ : A ≃⋆ₐ[ℂ] B, ∀ a : A, Φ a = ε • Ψ a := by
  refine ⟨fun hV0 ↦ ?_, fun ⟨ε, hε3, Ψ, hΦ⟩ a b c ↦ ?_⟩
  · obtain ⟨_, hu_center, hu_unit, hΨ_bij, hΨ1, hΨ_mul⟩ :=
      triple_preserver_bijective_mul hsurj hV0
    obtain ⟨ε, hε_eq⟩ := exists_algebraMap_eq_of_mem_center_of_isPrimeRing hu_center
    have hu_eq : Φ 1 = ε • (1 : B) := by
      rw [← hε_eq, Algebra.algebraMap_eq_smul_one]
    have hV0_1 : algMaxNumericalRange (Φ 1 * Φ 1 * Φ 1) = {1} := by
      rw [hV0 1 1 1, mul_one, mul_one, algMaxNumericalRange_one]
    have hV0_ε : algMaxNumericalRange (Φ 1 * Φ 1 * Φ 1) = {ε ^ 3} := by
      rw [hu_eq]
      have hmul : (ε • (1 : B)) * (ε • (1 : B)) * (ε • (1 : B)) = (ε ^ 3) • (1 : B) := by
        simp only [mul_smul_comm, mul_one, smul_smul]
        ring_nf
      rw [hmul, algMaxNumericalRange_smul, algMaxNumericalRange_one, Set.smul_set_singleton,
        smul_eq_mul, mul_one]
    have hε3 : ε ^ 3 = 1 := Set.singleton_eq_singleton_iff.mp (hV0_ε.symm.trans hV0_1)
    let Ψ₀ : A → B := fun a ↦ Ring.inverse (Φ 1) * Φ a
    have hΦ_eq : ∀ a : A, Φ a = ε • Ψ₀ a := fun a ↦ by
      calc Φ a = (Φ 1 * Ring.inverse (Φ 1)) * Φ a := by
            rw [Ring.mul_inverse_cancel (Φ 1) hu_unit, one_mul]
        _ = Φ 1 * Ψ₀ a := by rw [mul_assoc]
        _ = (ε • (1 : B)) * Ψ₀ a := by rw [hu_eq]
        _ = ε • Ψ₀ a := by rw [smul_mul_assoc, one_mul]
    have hΨ_V0 : ∀ a : A, algMaxNumericalRange (Ψ₀ a) = algMaxNumericalRange a := by
      intro a
      have hprod : Φ a * Φ 1 * Φ 1 = Ψ₀ a := by
        calc Φ a * Φ 1 * Φ 1 = (ε • Ψ₀ a) * (ε • (1 : B)) * (ε • (1 : B)) := by
              rw [hΦ_eq a, hu_eq]
          _ = (ε ^ 3) • Ψ₀ a := by
              simp only [mul_smul_comm, mul_one, smul_smul]
              ring_nf
          _ = Ψ₀ a := by rw [hε3, one_smul]
      calc algMaxNumericalRange (Ψ₀ a) = algMaxNumericalRange (Φ a * Φ 1 * Φ 1) := by rw [hprod]
        _ = algMaxNumericalRange (a * 1 * 1) := hV0 a 1 1
        _ = algMaxNumericalRange a := by simp
    have hΨ_add : ∀ a b : A, Ψ₀ (a + b) = Ψ₀ a + Ψ₀ b := by
      by_cases hscal : (⊥ : Subalgebra ℂ A) = ⊤
      · intro a b
        obtain ⟨c₁, hc₁⟩ :=
          Algebra.mem_bot.mp (show a ∈ (⊥ : Subalgebra ℂ A) by rw [hscal]; trivial)
        obtain ⟨c₂, hc₂⟩ :=
          Algebra.mem_bot.mp (show b ∈ (⊥ : Subalgebra ℂ A) by rw [hscal]; trivial)
        rw [Algebra.algebraMap_eq_smul_one] at hc₁ hc₂
        have hhom := map_smul_of_bijective_mul_algMaxNumericalRange hΨ_bij.2 hΨ_mul hΨ_V0
        calc Ψ₀ (a + b) = Ψ₀ ((c₁ + c₂) • (1 : A)) := by
              rw [← hc₁, ← hc₂, add_smul]
          _ = (c₁ + c₂) • Ψ₀ 1 := hhom (c₁ + c₂) 1
          _ = c₁ • Ψ₀ 1 + c₂ • Ψ₀ 1 := add_smul _ _ _
          _ = Ψ₀ (c₁ • 1) + Ψ₀ (c₂ • 1) := by dsimp only [Ψ₀]; rw [hhom c₁ 1, hhom c₂ 1]
          _ = Ψ₀ a + Ψ₀ b := by rw [hc₁, hc₂]
      · obtain ⟨p, hp, hp0, hp1⟩ := hA.exists_nontrivial_isStarProjection hscal
        exact Ring.map_add_of_bijective_mul_of_isPrimeRing Ψ₀ hΨ_bij hΨ_mul hp.isIdempotentElem
          hp0 hp1
    let Ψ : A ≃⋆ₐ[ℂ] B :=
      starAlgEquivOfBijectiveMulAddMaxRange hA hΨ_bij hΨ1 hΨ_add hΨ_mul hΨ_V0
    exact ⟨ε, hε3, Ψ, hΦ_eq⟩
  · have hprod : Φ a * Φ b * Φ c = Ψ (a * b * c) := by
      calc Φ a * Φ b * Φ c = (ε • Ψ a) * (ε • Ψ b) * (ε • Ψ c) := by rw [hΦ a, hΦ b, hΦ c]
        _ = (ε ^ 3) • (Ψ a * Ψ b * Ψ c) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
            ring_nf
        _ = Ψ (a * b * c) := by rw [hε3, one_smul, map_mul, map_mul]
    rw [hprod, algMaxNumericalRange_starAlgEquiv]

end TheoremThreeFour

end CStarAlgebra

namespace VonNeumannAlgebra

open _root_.VonNeumannAlgebra

section Corollary

/-- Let $M \subseteq \mathcal{B}(H_1)$ and $N \subseteq \mathcal{B}(H_2)$ be concrete factor
von Neumann algebras (`M.IsFactor`, `N.IsFactor`), and let $\Phi : M \to N$ be a surjective map.
Then
$$V_0(\Phi(a)\Phi(b)\Phi(c)) = V_0(abc) \quad \text{for all } a, b, c \in M$$
if and only if there exist a scalar $\varepsilon \in \mathbb{C}$ with $\varepsilon^3 = 1$ and a
unital $*$-isomorphism $\Psi : M \simeq_{\star} N$ such that $\Phi(a) = \varepsilon \Psi(a)$ for
all $a \in M$. -/
theorem factor_triple_preserver_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (hM : M.IsFactor) (hN : N.IsFactor) {Φ : M → N} (hsurj : Function.Surjective Φ) :
    (∀ a b c : M,
      CStarAlgebra.algMaxNumericalRange (Φ a * Φ b * Φ c) =
        CStarAlgebra.algMaxNumericalRange (a * b * c)) ↔
      ∃ ε : ℂ, ε ^ 3 = 1 ∧ ∃ Ψ : M ≃⋆ₐ[ℂ] N, ∀ a : M, Φ a = ε • Ψ a := by
  rcases subsingleton_or_nontrivial H₁ with hH₁ | hH₁
  · have hsubM : Subsingleton M := ⟨fun x y ↦ Subtype.ext (ContinuousLinearMap.ext fun v ↦
      Subsingleton.elim _ _)⟩
    have hsubN : Subsingleton N := ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := hsurj x
      obtain ⟨b, rfl⟩ := hsurj y
      rw [Subsingleton.elim a b]⟩
    refine ⟨fun _ ↦ ⟨1, one_pow 3, starAlgEquivOfSubsingleton, fun a ↦ Subsingleton.elim _ _⟩,
      fun _ a b c ↦ ?_⟩
    rw [algMaxNumericalRange_eq_empty_of_subsingleton,
      algMaxNumericalRange_eq_empty_of_subsingleton]
  · have _ : Nontrivial M := ⟨⟨1, 0, fun h ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : H₁)
      have hv' := DFunLike.congr_fun (congrArg Subtype.val h) v
      simp only [OneMemClass.coe_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
        ZeroMemClass.coe_zero, zero_apply] at hv'
      exact hv hv'⟩⟩
    have hprimeM : IsPrimeRing M := isPrimeRing_of_isFactor hM
    refine ⟨fun hV0 ↦ ?_, fun ⟨ε, hε3, Ψ, hΦ⟩ ↦ ?_⟩
    · have hH₂ : Nontrivial H₂ := by
        by_contra hsubH₂
        rw [not_nontrivial_iff_subsingleton] at hsubH₂
        have hsubN : Subsingleton N := ⟨fun x y ↦ Subtype.ext (ContinuousLinearMap.ext fun v ↦
          Subsingleton.elim _ _)⟩
        have h1M : CStarAlgebra.algMaxNumericalRange ((1 : M) * 1 * 1) = {1} := by
          rw [mul_one, mul_one, CStarAlgebra.algMaxNumericalRange_one]
        have h1N : CStarAlgebra.algMaxNumericalRange (Φ 1 * Φ 1 * Φ 1) = ∅ :=
          algMaxNumericalRange_eq_empty_of_subsingleton _
        have heq := (hV0 1 1 1).trans h1M
        rw [h1N] at heq
        exact Set.singleton_ne_empty 1 heq.symm
      have hprimeN : IsPrimeRing N := isPrimeRing_of_isFactor hN
      exact (CStarAlgebra.prime_realRankZero_triple_preserver_iff M.hasRealRankZero hsurj).mp hV0
    · have hH₂ : Nontrivial H₂ := by
        by_contra hsubH₂
        rw [not_nontrivial_iff_subsingleton] at hsubH₂
        have hsubN : Subsingleton N := ⟨fun x y ↦ Subtype.ext (ContinuousLinearMap.ext fun v ↦
          Subsingleton.elim _ _)⟩
        have h10 : (1 : M) = 0 := Ψ.injective (Subsingleton.elim (Ψ 1) (Ψ 0))
        exact one_ne_zero h10
      have hprimeN : IsPrimeRing N := isPrimeRing_of_isFactor hN
      exact (CStarAlgebra.prime_realRankZero_triple_preserver_iff M.hasRealRankZero hsurj).mpr
        ⟨ε, hε3, Ψ, hΦ⟩

end Corollary

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Orthogonal projection onto the first two coordinates of `EuclideanSpace ℂ (Fin 4)`. -/
noncomputable def blockProjLeft :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 ↦ ℂ)).symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.pi fun i : Fin 4 ↦
      if i.1 < 2 then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i else 0).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 ↦ ℂ)).toContinuousLinearMap)

/-- Coordinate evaluation formula for `blockProjLeft`. -/
@[simp]
theorem blockProjLeft_apply (v : EuclideanSpace ℂ (Fin 4)) (i : Fin 4) :
    blockProjLeft v i = if i.1 < 2 then v i else 0 := by
  fin_cases i <;> rfl

private noncomputable def coordFourUnit (i j : Fin 4) :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) j).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 ↦ ℂ)).toContinuousLinearMap).smulRight
    (PiLp.single 2 i (1 : ℂ))

@[simp]
private lemma coordFourUnit_apply (i j : Fin 4) (v : EuclideanSpace ℂ (Fin 4)) :
    coordFourUnit i j v = v j • PiLp.single 2 i (1 : ℂ) := rfl

private lemma coordFourUnit_mul (i j k l : Fin 4) :
    coordFourUnit i j * coordFourUnit k l = if j = k then coordFourUnit i l else 0 := by
  ext v m
  change (coordFourUnit i j (coordFourUnit k l v)) m = _
  simp only [coordFourUnit_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with hjk him hjm <;> simp_all [mul_comm]

private lemma isSelfAdjoint_blockProjLeft : IsSelfAdjoint blockProjLeft := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [PiLp.inner_apply, Fin.sum_univ_four, blockProjLeft_apply, RCLike.inner_apply]
  norm_num

private lemma blockProjLeft_sq : blockProjLeft * blockProjLeft = blockProjLeft := by
  ext v i
  fin_cases i <;> simp [mul_apply_eq_comp]

private lemma sum_coordFourUnit_diag_eq_one :
    coordFourUnit 0 0 + coordFourUnit 1 1 + coordFourUnit 2 2 + coordFourUnit 3 3 = 1 := by
  ext v m
  fin_cases m <;>
    simp [ContinuousLinearMap.one_def, coordFourUnit_apply, add_apply, PiLp.add_apply]

/-- Concrete non-factor block-diagonal von Neumann algebra $M_2(\mathbb{C}) \oplus M_2(\mathbb{C})$
on `EuclideanSpace ℂ (Fin 4)` defined as the commutant of the block projection `blockProjLeft`. -/
noncomputable def blockTwoByTwo : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 4)) :=
  (adjoin {blockProjLeft}).commutant

private lemma mem_blockTwoByTwo_iff {T : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)} :
    T ∈ blockTwoByTwo ↔ T * blockProjLeft = blockProjLeft * T := by
  rw [blockTwoByTwo, ← SetLike.mem_coe, coe_commutant_adjoin]
  have hstar : star ({blockProjLeft} :
      Set (EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4))) ⊆ {blockProjLeft} := by
    rintro T hx
    change star T = blockProjLeft at hx
    rw [Set.mem_singleton_iff, ← star_star T, hx, isSelfAdjoint_blockProjLeft.star_eq]
  rw [Set.union_eq_left.2 hstar, Set.mem_centralizer_iff]
  simp [eq_comm]

private lemma coordFourUnit_mem_blockTwoByTwo_left {i j : Fin 4} (hi : i < 2) (hj : j < 2) :
    coordFourUnit i j ∈ blockTwoByTwo := by
  rw [mem_blockTwoByTwo_iff]
  ext v m
  change coordFourUnit i j (blockProjLeft v) m = blockProjLeft (coordFourUnit i j v) m
  fin_cases i <;> fin_cases j <;> fin_cases m <;> simp_all [coordFourUnit_apply]

private lemma coordFourUnit_mem_blockTwoByTwo_right {i j : Fin 4} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    coordFourUnit i j ∈ blockTwoByTwo := by
  rw [mem_blockTwoByTwo_iff]
  ext v m
  change coordFourUnit i j (blockProjLeft v) m = blockProjLeft (coordFourUnit i j v) m
  fin_cases i <;> fin_cases j <;> fin_cases m <;> simp_all [coordFourUnit_apply]

private lemma blockProjLeft_mem_blockTwoByTwo : blockProjLeft ∈ blockTwoByTwo :=
  mem_blockTwoByTwo_iff.mpr rfl

private lemma blockProjLeft_mem_center :
    (⟨blockProjLeft, blockProjLeft_mem_blockTwoByTwo⟩ : blockTwoByTwo) ∈
      Subalgebra.center ℂ blockTwoByTwo :=
  Subalgebra.mem_center_iff.mpr fun x ↦ Subtype.ext (mem_blockTwoByTwo_iff.mp x.2)

private lemma coordFourUnit_mem_blockTwoByTwo_of_sameBlock {i j : Fin 4}
    (hij : (i < 2 ∧ j < 2) ∨ (2 ≤ i ∧ 2 ≤ j)) : coordFourUnit i j ∈ blockTwoByTwo :=
  hij.elim (fun h ↦ coordFourUnit_mem_blockTwoByTwo_left h.1 h.2)
    (fun h ↦ coordFourUnit_mem_blockTwoByTwo_right h.1 h.2)

/-- `blockTwoByTwo` ($M_2(\mathbb{C}) \oplus M_2(\mathbb{C})$) is **not** a factor: its center
contains the non-scalar projection `blockProjLeft`. -/
theorem not_isFactor_blockTwoByTwo : ¬ blockTwoByTwo.IsFactor := by
  intro hfac
  have hmem : blockProjLeft ∈ blockTwoByTwo.center :=
    mem_center_iff.mpr ⟨blockProjLeft_mem_blockTwoByTwo, by
      rw [mem_commutant_iff]
      intro x hx
      exact mem_blockTwoByTwo_iff.mp hx⟩
  rw [isFactor_iff.mp hfac, _root_.VonNeumannAlgebra.mem_bot] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 4) ↦ w 0)
    (DFunLike.congr_fun hc (PiLp.single 2 0 1))
  have h2 := congrArg (fun w : EuclideanSpace ℂ (Fin 4) ↦ w 2)
    (DFunLike.congr_fun hc (PiLp.single 2 2 1))
  have h0' : c = 1 := by simpa [Algebra.algebraMap_eq_smul_one] using h0
  have h2' : c = 0 := by simpa [Algebra.algebraMap_eq_smul_one] using h2
  exact one_ne_zero (h0'.symm.trans h2')

/-- `blockTwoByTwo` ($M_2(\mathbb{C}) \oplus M_2(\mathbb{C})$) has no Type $\mathrm{I}_1$ central
summands. -/
theorem not_hasTypeIOneCentralSummand_blockTwoByTwo :
    ¬ blockTwoByTwo.HasTypeIOneCentralSummand := by
  rw [hasTypeIOneCentralSummand_iff]
  rintro ⟨z, hz0, hz_central, hz_ab⟩
  let E (i j : Fin 4) (hij : (i < 2 ∧ j < 2) ∨ (2 ≤ i ∧ 2 ≤ j)) : blockTwoByTwo :=
    ⟨coordFourUnit i j, coordFourUnit_mem_blockTwoByTwo_of_sameBlock hij⟩
  have hzx (x : blockTwoByTwo) : z * x * z = z * x := by
    rw [mul_assoc, hz_central.mul_comm x, ← mul_assoc,
      hz_central.isStarProjection.isIdempotentElem.eq]
  have hdiag_zero : ∀ (i j : Fin 4) (hij : i ≠ j)
      (hi : (i < 2 ∧ i < 2) ∨ (2 ≤ i ∧ 2 ≤ i))
      (hij' : (i < 2 ∧ j < 2) ∨ (2 ≤ i ∧ 2 ≤ j))
      (hji' : (j < 2 ∧ i < 2) ∨ (2 ≤ j ∧ 2 ≤ i)),
      z * E i i hi = 0 := fun i j hij hi hij' hji' ↦ by
    have hcomm := hz_ab.corner_mul_comm (E i i hi) (E i j hij')
    have h1 : (z * E i i hi * z) * (z * E i j hij' * z) = z * E i j hij' := by
      rw [hzx, hzx]
      calc (z * E i i hi) * (z * E i j hij')
          = (z * E i i hi * z) * E i j hij' := by simp only [mul_assoc]
        _ = (z * E i i hi) * E i j hij' := by rw [hzx]
        _ = z * (E i i hi * E i j hij') := by rw [mul_assoc]
        _ = z * E i j hij' := by
              congr 1; apply Subtype.ext; simp [E, coordFourUnit_mul]
    have h2 : (z * E i j hij' * z) * (z * E i i hi * z) = 0 := by
      rw [hzx, hzx]
      have hmul0 : E i j hij' * E i i hi = 0 := by
        apply Subtype.ext; simp [E, coordFourUnit_mul, hij.symm]
      calc (z * E i j hij') * (z * E i i hi)
          = (z * E i j hij' * z) * E i i hi := by simp only [mul_assoc]
        _ = (z * E i j hij') * E i i hi := by rw [hzx]
        _ = z * (E i j hij' * E i i hi) := by rw [mul_assoc]
        _ = 0 := by rw [hmul0, mul_zero]
    have hzij : z * E i j hij' = 0 := h1.symm.trans (hcomm.trans h2)
    calc z * E i i hi = z * (E i j hij' * E j i hji') := by
          congr 1; apply Subtype.ext; simp [E, coordFourUnit_mul]
      _ = (z * E i j hij') * E j i hji' := by rw [mul_assoc]
      _ = 0 := by rw [hzij, zero_mul]
  have h00 := hdiag_zero 0 1 (by decide) (Or.inl ⟨by decide, by decide⟩)
    (Or.inl ⟨by decide, by decide⟩) (Or.inl ⟨by decide, by decide⟩)
  have h11 := hdiag_zero 1 0 (by decide) (Or.inl ⟨by decide, by decide⟩)
    (Or.inl ⟨by decide, by decide⟩) (Or.inl ⟨by decide, by decide⟩)
  have h22 := hdiag_zero 2 3 (by decide) (Or.inr ⟨by decide, by decide⟩)
    (Or.inr ⟨by decide, by decide⟩) (Or.inr ⟨by decide, by decide⟩)
  have h33 := hdiag_zero 3 2 (by decide) (Or.inr ⟨by decide, by decide⟩)
    (Or.inr ⟨by decide, by decide⟩) (Or.inr ⟨by decide, by decide⟩)
  have hsum : E 0 0 (Or.inl ⟨by decide, by decide⟩) + E 1 1 (Or.inl ⟨by decide, by decide⟩) +
      E 2 2 (Or.inr ⟨by decide, by decide⟩) + E 3 3 (Or.inr ⟨by decide, by decide⟩) = 1 :=
    Subtype.ext sum_coordFourUnit_diag_eq_one
  apply hz0
  calc z = z * 1 := (mul_one z).symm
    _ = z * (E 0 0 (Or.inl ⟨by decide, by decide⟩) + E 1 1 (Or.inl ⟨by decide, by decide⟩) +
          E 2 2 (Or.inr ⟨by decide, by decide⟩) + E 3 3 (Or.inr ⟨by decide, by decide⟩)) := by
          rw [hsum]
    _ = z * E 0 0 (Or.inl ⟨by decide, by decide⟩) + z * E 1 1 (Or.inl ⟨by decide, by decide⟩) +
          z * E 2 2 (Or.inr ⟨by decide, by decide⟩) +
          z * E 3 3 (Or.inr ⟨by decide, by decide⟩) := by simp only [mul_add]
    _ = 0 := by rw [h00, h11, h22, h33, add_zero, add_zero, add_zero]

/-- Intended-domain witness for `VonNeumannAlgebra.triple_preserver_iff`: on the non-factor
von Neumann algebra `blockTwoByTwo` ($M_2(\mathbb{C}) \oplus M_2(\mathbb{C})$), which has no
Type $\mathrm{I}_1$ central summands, multiplying by the non-scalar central cube root of unity
$u = p_0 + \omega (1 - p_0)$ gives a surjective triple-product $V_0$-preserver whose extracted
representation matches $u$. -/
theorem triple_preserver_witness_nonfactor_blockTwoByTwo :
    ∃ (u : blockTwoByTwo) (Φ : blockTwoByTwo → blockTwoByTwo),
      Nontrivial blockTwoByTwo ∧
      ¬ blockTwoByTwo.IsFactor ∧
      ¬ blockTwoByTwo.HasTypeIOneCentralSummand ∧
      u ∈ Subalgebra.center ℂ blockTwoByTwo ∧
      u ∉ (⊥ : Subalgebra ℂ blockTwoByTwo) ∧
      u ^ 3 = 1 ∧
      Function.Surjective Φ ∧
      (∀ a b c : blockTwoByTwo,
        CStarAlgebra.algMaxNumericalRange (Φ a * Φ b * Φ c) =
          CStarAlgebra.algMaxNumericalRange (a * b * c)) ∧
      ∃ u' ∈ Subalgebra.center ℂ blockTwoByTwo, u' ^ 3 = 1 ∧
        ∃ Ψ : blockTwoByTwo ≃⋆ₐ[ℂ] blockTwoByTwo, ∀ a, Φ a = u' * Ψ a := by
  have _ : Nontrivial blockTwoByTwo := ⟨⟨1, 0, fun h ↦ by
    have hv := congrArg (fun w : EuclideanSpace ℂ (Fin 4) ↦ w 0)
      (DFunLike.congr_fun (congrArg Subtype.val h) (PiLp.single 2 0 (1 : ℂ)))
    simp at hv⟩⟩
  let p₀ : blockTwoByTwo := ⟨blockProjLeft, blockProjLeft_mem_blockTwoByTwo⟩
  have hp₀_sq : p₀ * p₀ = p₀ := Subtype.ext blockProjLeft_sq
  have hp₀_center : p₀ ∈ Subalgebra.center ℂ blockTwoByTwo := blockProjLeft_mem_center
  let u : blockTwoByTwo := p₀ + omegaThree • (1 - p₀)
  have hu_center : u ∈ Subalgebra.center ℂ blockTwoByTwo :=
    add_mem hp₀_center (Subalgebra.smul_mem _ (sub_mem (one_mem _) hp₀_center) _)
  have hu_not_bot : u ∉ (⊥ : Subalgebra ℂ blockTwoByTwo) := by
    intro hmem
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hmem
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 4) ↦ w 0)
      (DFunLike.congr_fun (congrArg Subtype.val hc) (PiLp.single 2 0 (1 : ℂ)))
    have h2 := congrArg (fun w : EuclideanSpace ℂ (Fin 4) ↦ w 2)
      (DFunLike.congr_fun (congrArg Subtype.val hc) (PiLp.single 2 2 (1 : ℂ)))
    have h0' : c = 1 := by simpa [u, p₀, Algebra.algebraMap_eq_smul_one] using h0
    have h2' : c = omegaThree := by simpa [u, p₀, Algebra.algebraMap_eq_smul_one] using h2
    exact omegaThree_ne_one (h2'.symm.trans h0')
  have hu3 : u ^ 3 = 1 := by
    have horth1 : p₀ * (1 - p₀) = 0 := by rw [mul_sub, mul_one, hp₀_sq, sub_self]
    have horth2 : (1 - p₀) * p₀ = 0 := by rw [sub_mul, one_mul, hp₀_sq, sub_self]
    have h1p₀_sq : (1 - p₀) * (1 - p₀) = 1 - p₀ := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hp₀_sq, sub_self, sub_zero]
    have hu2 : u * u = p₀ + omegaThree ^ 2 • (1 - p₀) := by
      dsimp only [u]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hp₀_sq, horth1,
        horth2, h1p₀_sq, smul_zero, add_zero, zero_add, sq]
    have hpow3 : u ^ 3 = u * u * u := by simp only [pow_succ, pow_zero, one_mul]
    calc u ^ 3 = (p₀ + omegaThree ^ 2 • (1 - p₀)) * (p₀ + omegaThree • (1 - p₀)) := by
          rw [hpow3, hu2]
      _ = p₀ + (omegaThree * omegaThree ^ 2) • (1 - p₀) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hp₀_sq, horth1,
            horth2, h1p₀_sq, smul_zero, add_zero, zero_add]
      _ = 1 := by
          rw [show omegaThree * omegaThree ^ 2 = omegaThree ^ 3 by ring, omegaThree_pow_three,
            one_smul, add_sub_cancel]
  let Φ : blockTwoByTwo → blockTwoByTwo := fun a ↦ u * a
  have hsurj : Function.Surjective Φ := fun y ↦ ⟨u ^ 2 * y, by
    dsimp only [Φ]
    rw [← mul_assoc, show u * u ^ 2 = u ^ 3 by simp only [pow_succ, pow_zero, one_mul, mul_assoc],
      hu3, one_mul]⟩
  have hiff := triple_preserver_iff not_hasTypeIOneCentralSummand_blockTwoByTwo hsurj
  have hV0 : ∀ a b c : blockTwoByTwo,
      CStarAlgebra.algMaxNumericalRange (Φ a * Φ b * Φ c) =
        CStarAlgebra.algMaxNumericalRange (a * b * c) :=
    hiff.mpr ⟨u, hu_center, hu3, StarAlgEquiv.refl ℂ blockTwoByTwo, fun _ ↦ rfl⟩
  exact ⟨u, Φ, inferInstance, not_isFactor_blockTwoByTwo,
    not_hasTypeIOneCentralSummand_blockTwoByTwo, hu_center, hu_not_bot, hu3, hsurj, hV0,
    hiff.mp hV0⟩

private instance instNontrivialEuclideanSpaceTwoPres :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) :=
  ⟨⟨PiLp.single 2 (0 : Fin 2) (1 : ℂ), 0, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
    simp at h0⟩⟩

/-- Intended-domain witness for `VonNeumannAlgebra.triple_preserver_iff` on the noncommutative
factor `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`. -/
theorem triple_preserver_witness_top_euclideanSpace_two :
    let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
    ∃ (ε : ℂ) (Φ : M → M),
      ε ^ 3 = 1 ∧ ε ≠ 1 ∧ (∀ a : M, Φ a = ε • a) ∧
      Nontrivial M ∧
      ¬ M.HasTypeIOneCentralSummand ∧
      Function.Surjective Φ ∧
      (∀ a b c : M,
        CStarAlgebra.algMaxNumericalRange (Φ a * Φ b * Φ c) =
          CStarAlgebra.algMaxNumericalRange (a * b * c)) ∧
      ∃ u ∈ Subalgebra.center ℂ M, u ^ 3 = 1 ∧ ∃ Ψ : M ≃⋆ₐ[ℂ] M, ∀ a : M, Φ a = u * Ψ a := by
  intro M
  let Φ : M → M := fun a ↦ omegaThree • a
  have _ : Nontrivial M := ⟨⟨1, 0, fun h ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
      (DFunLike.congr_fun (congrArg Subtype.val h) (PiLp.single 2 0 (1 : ℂ)))
    simp at h0⟩⟩
  have hsurj : Function.Surjective Φ := fun y ↦ ⟨omegaThree ^ 2 • y, by
    dsimp only [Φ]
    rw [smul_smul, show omegaThree * omegaThree ^ 2 = omegaThree ^ 3 by ring,
      omegaThree_pow_three, one_smul]⟩
  have hiff := triple_preserver_iff not_hasTypeIOneCentralSummand_top_euclideanSpace_two hsurj
  have hV0 : ∀ a b c : M,
      CStarAlgebra.algMaxNumericalRange (Φ a * Φ b * Φ c) =
        CStarAlgebra.algMaxNumericalRange (a * b * c) := fun a b c ↦ by
    have hprod : Φ a * Φ b * Φ c = a * b * c := by
      dsimp only [Φ]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [show omegaThree * (omegaThree * omegaThree) = omegaThree ^ 3 by ring,
        omegaThree_pow_three, one_smul]
    rw [hprod]
  exact ⟨omegaThree, Φ, omegaThree_pow_three, omegaThree_ne_one, fun _ ↦ rfl, inferInstance,
    not_hasTypeIOneCentralSummand_top_euclideanSpace_two, hsurj, hV0, hiff.mp hV0⟩

/-- Intended-domain witness for `VonNeumannAlgebra.factor_triple_preserver_iff` on the
$1$-dimensional factor `⊤ : VonNeumannAlgebra ℂ`. -/
theorem factor_triple_preserver_witness_top_complex :
    let M : VonNeumannAlgebra ℂ := ⊤
    ∃ (ε : ℂ) (Φ : M → M),
      ε ^ 3 = 1 ∧ ε ≠ 1 ∧ (∀ a : M, Φ a = ε • a) ∧
      M.IsFactor ∧
      Function.Surjective Φ ∧
      (∀ a b c : M,
        CStarAlgebra.algMaxNumericalRange (Φ a * Φ b * Φ c) =
          CStarAlgebra.algMaxNumericalRange (a * b * c)) ∧
      ∃ ε' : ℂ, ε' ^ 3 = 1 ∧ ∃ Ψ : M ≃⋆ₐ[ℂ] M, ∀ a : M, Φ a = ε' • Ψ a := by
  intro M
  let Φ : M → M := fun a ↦ omegaThree • a
  have hsurj : Function.Surjective Φ := fun y ↦ ⟨omegaThree ^ 2 • y, by
    dsimp only [Φ]
    rw [smul_smul, show omegaThree * omegaThree ^ 2 = omegaThree ^ 3 by ring,
      omegaThree_pow_three, one_smul]⟩
  have hfac : M.IsFactor := isFactor_top
  have hiff := factor_triple_preserver_iff hfac hfac hsurj
  have hV0 : ∀ a b c : M,
      CStarAlgebra.algMaxNumericalRange (Φ a * Φ b * Φ c) =
        CStarAlgebra.algMaxNumericalRange (a * b * c) :=
    hiff.mpr ⟨omegaThree, omegaThree_pow_three, StarAlgEquiv.refl ℂ M, fun _ ↦ rfl⟩
  exact ⟨omegaThree, Φ, omegaThree_pow_three, omegaThree_ne_one, fun _ ↦ rfl, hfac, hsurj, hV0,
    hiff.mp hV0⟩

end ConcreteWitnesses

end VonNeumannAlgebra

namespace CStarAlgebra

open _root_.CStarAlgebra

section ConcreteWitnesses

/-- Intended-domain witness for `CStarAlgebra.prime_realRankZero_triple_preserver_iff` on the
noncommutative prime real-rank-zero $C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem prime_realRankZero_triple_preserver_witness_cstarMatrix_two :
    ∃ (ε : ℂ) (Φ : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ),
      ε ^ 3 = 1 ∧ ε ≠ 1 ∧ (∀ a, Φ a = ε • a) ∧
      IsPrimeRing (CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      HasRealRankZero (CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      Function.Surjective Φ ∧
      (∀ a b c : CStarMatrix (Fin 2) (Fin 2) ℂ,
        algMaxNumericalRange (Φ a * Φ b * Φ c) = algMaxNumericalRange (a * b * c)) ∧
      ∃ ε' : ℂ, ε' ^ 3 = 1 ∧
        ∃ Ψ : CStarMatrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ,
          ∀ a, Φ a = ε' • Ψ a := by
  let Φ : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ :=
    fun a ↦ omegaThree • a
  have _ : IsPrimeRing (CStarMatrix (Fin 2) (Fin 2) ℂ) := isPrimeRing_cstarMatrix_fin_two
  have hrr0 : HasRealRankZero (CStarMatrix (Fin 2) (Fin 2) ℂ) := hasRealRankZero_cstarMatrix 2
  have hsurj : Function.Surjective Φ := fun y ↦ ⟨omegaThree ^ 2 • y, by
    dsimp only [Φ]
    rw [smul_smul, show omegaThree * omegaThree ^ 2 = omegaThree ^ 3 by ring,
      omegaThree_pow_three, one_smul]⟩
  have hiff := prime_realRankZero_triple_preserver_iff hrr0 hsurj
  have hV0 : ∀ a b c : CStarMatrix (Fin 2) (Fin 2) ℂ,
      algMaxNumericalRange (Φ a * Φ b * Φ c) = algMaxNumericalRange (a * b * c) :=
    hiff.mpr ⟨omegaThree, omegaThree_pow_three, StarAlgEquiv.refl ℂ _, fun _ ↦ rfl⟩
  exact ⟨omegaThree, Φ, omegaThree_pow_three, omegaThree_ne_one, fun _ ↦ rfl, inferInstance, hrr0,
    hsurj, hV0, hiff.mp hV0⟩

/-- Intended-domain witness for `CStarAlgebra.prime_realRankZero_triple_preserver_iff` on the
$1$-dimensional prime real-rank-zero $C^*$-algebra `ℂ`. -/
theorem prime_realRankZero_triple_preserver_witness_complex :
    ∃ (ε : ℂ) (Φ : ℂ → ℂ),
      ε ^ 3 = 1 ∧ ε ≠ 1 ∧ (∀ a, Φ a = ε • a) ∧
      IsPrimeRing ℂ ∧
      HasRealRankZero ℂ ∧
      Function.Surjective Φ ∧
      (∀ a b c : ℂ, algMaxNumericalRange (Φ a * Φ b * Φ c) = algMaxNumericalRange (a * b * c)) ∧
      ∃ ε' : ℂ, ε' ^ 3 = 1 ∧ ∃ Ψ : ℂ ≃⋆ₐ[ℂ] ℂ, ∀ a : ℂ, Φ a = ε' • Ψ a := by
  let Φ : ℂ → ℂ := fun z ↦ omegaThree • z
  have _ : IsSimpleRing ℂ := DivisionRing.isSimpleRing ℂ
  have _ : IsPrimeRing ℂ := inferInstance
  have hrr0 : HasRealRankZero ℂ := hasRealRankZero_complex
  have hsurj : Function.Surjective Φ := fun y ↦ ⟨omegaThree ^ 2 • y, by
    dsimp only [Φ]
    rw [smul_smul, show omegaThree * omegaThree ^ 2 = omegaThree ^ 3 by ring,
      omegaThree_pow_three, one_smul]⟩
  have hiff := prime_realRankZero_triple_preserver_iff hrr0 hsurj
  have hV0 : ∀ a b c : ℂ,
      algMaxNumericalRange (Φ a * Φ b * Φ c) = algMaxNumericalRange (a * b * c) :=
    hiff.mpr ⟨omegaThree, omegaThree_pow_three, StarAlgEquiv.refl ℂ ℂ, fun _ ↦ rfl⟩
  exact ⟨omegaThree, Φ, omegaThree_pow_three, omegaThree_ne_one, fun _ ↦ rfl, inferInstance, hrr0,
    hsurj, hV0, hiff.mp hV0⟩

end ConcreteWitnesses

end CStarAlgebra

end Papers.arxiv_2607_12623
