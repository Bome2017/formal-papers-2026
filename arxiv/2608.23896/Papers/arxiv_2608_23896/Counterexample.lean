module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ikhan Choi, Sunghyeon Jo, "A counterexample
   to Haagerup's problem on subadditive weights", arXiv:2608.23896,
   https://arxiv.org/abs/2608.23896v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.VonNeumannAlgebra.Weights
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2608_23896.Operators

import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.InnerProductSpace.UltraweakTopology
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Counterexample to Haagerup's First Problem on Subadditive Weights

This module formalizes the main results and complete proof of Choi and Jo (`arXiv:2608.23896`,
`arXiv:2608.23896v1`), constructing a subadditive weight on $\mathcal{B}(H)$ for any separable
infinite-dimensional complex Hilbert space $H$ that preserves directed suprema on
$\mathcal{B}(H)_+$ yet fails to be $\sigma$-weakly lower semi-continuous, resolving Haagerup's
first problem (1975) in the negative under standard Lean axioms.

## Main declarations

* `sigmaWeaklyLSC_preservesDirectedSuprema`, `sigmaWeaklyLSC_preservesDirectedSuprema_net`:
  every $\sigma$-weakly lower semi-continuous subadditive weight preserves directed suprema.
* `choiJoWeight`, `isSubadditiveWeight_choiJoWeight`: the subadditive weight
  $\varphi(x) = \inf\{\|a\|_1 : x \le q_a,\ a \in \ell^1(\mathbb{N})^+\}$ on $\mathcal{B}(H_0)$.
* `exists_weakStar_c0_subnet_of_norm_le`, `tendsto_ultraweak_projTail_qSeriesCLM`,
  `preservesDirectedSuprema_choiJoWeight`: Kelley weak$^*$ ($c_0(\mathbb{N})^*$) subnet
  extraction, diagonal $\sigma$-weak convergence, and preservation of directed suprema.
* `tendsto_ultraweak_qGen_one_sub_projTail`, `choiJoWeight_qGen_eq_one`,
  `choiJoWeight_one_sub_projTail`, `not_isSigmaWeaklyLowerSemicontinuous_choiJoWeight`: failure of
  $\sigma$-weak lower semi-continuity along $q_{n+1} \to 1 - p$.
* `choiJoWeight_counterexample`,
  `exists_subadditiveWeight_preservesDirectedSuprema_not_sigmaWeaklyLSC`: concrete counterexample
  on `H₀` and main theorem on any separable infinite-dimensional complex Hilbert space $H$.

## Source correspondence

* `hfp.tex`:
  * Section 1 (lines 36–37): `sigmaWeaklyLSC_preservesDirectedSuprema`,
    `sigmaWeaklyLSC_preservesDirectedSuprema_net`.
  * Section 2, Theorem (lines 48–50): `separableSpace_H₀`, `not_finiteDimensional_H₀`,
    `choiJoWeight_counterexample`,
    `exists_subadditiveWeight_preservesDirectedSuprema_not_sigmaWeaklyLSC`.
  * Section 2, Proof (lines 55–78): `choiJoWeight`, `choiJoWeight_eq_sInf`, `choiJoWeight_zero`,
    `isSubadditiveWeight_choiJoWeight`, `exists_weakStar_c0_subnet_of_norm_le`,
    `tendsto_ultraweak_projTail_qSeriesCLM`, `xiSeq`, `projTail_xiSeq`,
    `norm_sq_cfc_sqrt_eq_re_inner`, `tendsto_re_inner_xiSeq`,
    `preservesDirectedSuprema_choiJoWeight`, `tendsto_ultraweak_qGen_one_sub_projTail`,
    `choiJoWeight_qGen_le_one`, `choiJoWeight_qGen_eq_one`, `re_inner_one_sub_projTail_etaVec`,
    `not_exists_qSeriesCLM_ge_one_sub_projTail`, `choiJoWeight_one_sub_projTail`,
    `liminf_choiJoWeight_qGen_lt_one_sub_projTail`,
    `not_isSigmaWeaklyLowerSemicontinuous_choiJoWeight`.

## Formalization Notes

None.
-/

public section

open Filter Topology TauCeti
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2608_23896

/-! ### $\sigma$-Weak Lower Semi-Continuity Implies Preservation of Directed Suprema -/

/-- Every $\sigma$-weakly lower semi-continuous subadditive weight on a concrete von Neumann
algebra preserves directed suprema. -/
theorem sigmaWeaklyLSC_preservesDirectedSuprema {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : M.IsSubadditiveWeight φ) (hlsc : M.IsSigmaWeaklyLowerSemicontinuous φ) :
    M.PreservesDirectedSuprema φ :=
  hφ.preservesDirectedSuprema_of_isSigmaWeaklyLowerSemicontinuous hlsc

/-- Every $\sigma$-weakly lower semi-continuous subadditive weight preserves the supremum of any
monotone net of positive operators in `M` admitting a least upper bound. -/
theorem sigmaWeaklyLSC_preservesDirectedSuprema_net {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : M.IsSubadditiveWeight φ) (hlsc : M.IsSigmaWeaklyLowerSemicontinuous φ)
    {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirected ι (· ≤ ·)]
    (x : ι → M) (xSup : M) (hpos : ∀ i, 0 ≤ x i) (hmono : Monotone x)
    (hlub : IsLUB (Set.range x) xSup) : φ xSup = ⨆ i : ι, φ (x i) :=
  (sigmaWeaklyLSC_preservesDirectedSuprema hφ hlsc).map_isLUB_range x xSup hpos hmono hlub

/-! ### Definition and Subadditive Weight Property of `choiJoWeight` -/

/-- The subadditive weight $\varphi(x) = \inf\{\|a\|_1 : x \le q_a,\ a \in \ell^1(\mathbb{N})^+\}$
on $\mathcal{B}(H_0) = (\top : \mathrm{VonNeumannAlgebra}\ H_0)$. -/
noncomputable def choiJoWeight (x : (⊤ : VonNeumannAlgebra H₀)) : ℝ≥0∞ :=
  ⨅ (a : lp (fun _ : ℕ ↦ ℂ) 1) (_ : ∀ k, 0 ≤ a k) (_ : (x : H₀ →L[ℂ] H₀) ≤ qSeriesCLM a),
    ENNReal.ofReal ‖a‖
/-- Unapplied definitional equality for `choiJoWeight`. -/
theorem choiJoWeight_def : choiJoWeight = fun x : (⊤ : VonNeumannAlgebra H₀) ↦
    ⨅ (a : lp (fun _ : ℕ ↦ ℂ) 1) (_ : ∀ k, 0 ≤ a k) (_ : (x : H₀ →L[ℂ] H₀) ≤ qSeriesCLM a),
      ENNReal.ofReal ‖a‖ := by rfl
/-- Pointwise evaluation formula for `choiJoWeight`. -/
theorem choiJoWeight_apply (x : (⊤ : VonNeumannAlgebra H₀)) : choiJoWeight x =
    ⨅ (a : lp (fun _ : ℕ ↦ ℂ) 1) (_ : ∀ k, 0 ≤ a k) (_ : (x : H₀ →L[ℂ] H₀) ≤ qSeriesCLM a),
      ENNReal.ofReal ‖a‖ := by rfl
/-- Set-infimum characterization
$\varphi(x) = \inf\{\|a\|_1 : a \in \ell^1(\mathbb{N})^+,\ x \le q_a\}$. -/
theorem choiJoWeight_eq_sInf (x : (⊤ : VonNeumannAlgebra H₀)) :
    choiJoWeight x = sInf {w : ℝ≥0∞ | ∃ a : lp (fun _ : ℕ ↦ ℂ) 1,
      (∀ k, 0 ≤ a k) ∧ (x : H₀ →L[ℂ] H₀) ≤ qSeriesCLM a ∧ w = ENNReal.ofReal ‖a‖} := by
  rw [choiJoWeight_apply]
  exact le_antisymm
    (le_sInf fun _ ⟨a, ha, hx, h⟩ ↦ h ▸ iInf_le_of_le a (iInf_le_of_le ha (iInf_le _ hx)))
    (le_iInf fun a ↦ le_iInf fun ha ↦ le_iInf fun hx ↦ sInf_le ⟨a, ha, hx, rfl⟩)
private lemma choiJoWeight_le_of_le {x : (⊤ : VonNeumannAlgebra H₀)} {a : lp (fun _ : ℕ ↦ ℂ) 1}
    (ha : ∀ k, 0 ≤ a k) (hxa : (x : H₀ →L[ℂ] H₀) ≤ qSeriesCLM a) :
    choiJoWeight x ≤ ENNReal.ofReal ‖a‖ := by
  rw [choiJoWeight_apply]; exact iInf_le_of_le a (iInf_le_of_le ha (iInf_le _ hxa))
private lemma exists_lt_of_choiJoWeight_lt {x : (⊤ : VonNeumannAlgebra H₀)} {c : ℝ≥0∞}
    (h : choiJoWeight x < c) : ∃ a : lp (fun _ : ℕ ↦ ℂ) 1,
      (∀ k, 0 ≤ a k) ∧ (x : H₀ →L[ℂ] H₀) ≤ qSeriesCLM a ∧ ENNReal.ofReal ‖a‖ < c := by
  rw [choiJoWeight_apply] at h
  obtain ⟨a, ha1⟩ := iInf_lt_iff.mp h; obtain ⟨ha_pos, ha2⟩ := iInf_lt_iff.mp ha1
  obtain ⟨hxa, hn⟩ := iInf_lt_iff.mp ha2; exact ⟨a, ha_pos, hxa, hn⟩
/-- `choiJoWeight` vanishes at `0`. -/
@[simp] theorem choiJoWeight_zero : choiJoWeight 0 = 0 :=
  le_antisymm ((choiJoWeight_le_of_le (a := 0) (fun _ ↦ by simp) (by simp [map_zero])).trans
    (by simp)) bot_le

private lemma nnreal_smul_clm_le (r : ℝ≥0) {A B : H₀ →L[ℂ] H₀} (h : A ≤ B) :
    (r : ℂ) • A ≤ (r : ℂ) • B := by
  rw [← sub_nonneg, show (r : ℂ) • B - (r : ℂ) • A = (r : ℂ) • (B - A) from
    (smul_sub (r : ℂ) B A).symm, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def']
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h)
  refine ⟨?_, fun ξ ↦ ?_⟩
  · rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
      hpos.isSelfAdjoint.star_eq]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, inner_smul_left,
      Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul]
    exact mul_nonneg r.coe_nonneg (by simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using
      (ContinuousLinearMap.isPositive_def'.mp hpos).2 ξ)
private lemma choiJoWeight_smul_le {r : ℝ≥0} (hr : 0 < r) (x : (⊤ : VonNeumannAlgebra H₀)) :
    choiJoWeight ((r : ℂ) • x) ≤ (r : ℝ≥0∞) * choiJoWeight x := by
  by_cases htop : choiJoWeight x = ⊤
  · simp [htop, ENNReal.mul_top (by positivity : (r : ℝ≥0∞) ≠ 0)]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hr_ne : (r : ℝ≥0∞) ≠ 0 := by positivity
  obtain ⟨a, ha_pos, hxa, hnorm_lt⟩ := exists_lt_of_choiJoWeight_lt (ENNReal.lt_add_right htop
    (ENNReal.div_pos (by positivity : (ε : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top).ne')
  have hb_pos : ∀ k, 0 ≤ ((r : ℂ) • a) k := fun k ↦
    mul_nonneg (Complex.nonneg_iff.mpr ⟨r.coe_nonneg, rfl⟩) (ha_pos k)
  have hxb : (((r : ℂ) • x : (⊤ : VonNeumannAlgebra H₀)) : H₀ →L[ℂ] H₀) ≤
      qSeriesCLM ((r : ℂ) • a) := by
    rw [show (((r : ℂ) • x : (⊤ : VonNeumannAlgebra H₀)) : H₀ →L[ℂ] H₀) =
        (r : ℂ) • (x : H₀ →L[ℂ] H₀) from rfl, map_smul]; exact nnreal_smul_clm_le r hxa
  have hle_norm := hnorm_lt.le
  calc choiJoWeight ((r : ℂ) • x)
      ≤ (r : ℝ≥0∞) * ENNReal.ofReal ‖a‖ := (choiJoWeight_le_of_le hb_pos hxb).trans_eq (by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg,
          ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal])
    _ ≤ (r : ℝ≥0∞) * (choiJoWeight x + (ε : ℝ≥0∞) / (r : ℝ≥0∞)) := by gcongr
    _ = (r : ℝ≥0∞) * choiJoWeight x + (ε : ℝ≥0∞) := by
        rw [mul_add, ENNReal.mul_div_cancel hr_ne ENNReal.coe_ne_top]

/-- `choiJoWeight` is a subadditive weight on $\mathcal{B}(H_0)$. -/
theorem isSubadditiveWeight_choiJoWeight :
    (⊤ : VonNeumannAlgebra H₀).IsSubadditiveWeight choiJoWeight := by
  rw [VonNeumannAlgebra.isSubadditiveWeight_iff]
  refine ⟨choiJoWeight_zero, fun {x y} _ hxy ↦ ?_, fun {x y} _ _ ↦ ?_, fun r {x} _ ↦ ?_⟩
  · rw [choiJoWeight_apply]
    exact le_iInf fun a ↦ le_iInf fun ha ↦ le_iInf fun hya ↦
      choiJoWeight_le_of_le ha ((Subtype.coe_le_coe.mpr hxy).trans hya)
  · by_cases hx : choiJoWeight x = ⊤; · simp [hx]
    by_cases hy : choiJoWeight y = ⊤; · simp [hy]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε2 : ((ε : ℝ≥0∞) / 2) ≠ 0 := (ENNReal.div_pos (by positivity) (by simp)).ne'
    obtain ⟨a, ha_pos, hxa, ha_norm⟩ := exists_lt_of_choiJoWeight_lt (ENNReal.lt_add_right hx hε2)
    obtain ⟨b, hb_pos, hyb, hb_norm⟩ := exists_lt_of_choiJoWeight_lt (ENNReal.lt_add_right hy hε2)
    have hxy_ab : (((x + y : (⊤ : VonNeumannAlgebra H₀)) : H₀ →L[ℂ] H₀)) ≤
        qSeriesCLM (a + b) := by
      rw [show (((x + y : (⊤ : VonNeumannAlgebra H₀)) : H₀ →L[ℂ] H₀)) =
          (x : H₀ →L[ℂ] H₀) + (y : H₀ →L[ℂ] H₀) from rfl, map_add]; exact add_le_add hxa hyb
    calc choiJoWeight (x + y)
        ≤ ENNReal.ofReal ‖a‖ + ENNReal.ofReal ‖b‖ :=
          (choiJoWeight_le_of_le (fun k ↦ add_nonneg (ha_pos k) (hb_pos k)) hxy_ab).trans
            ((ENNReal.ofReal_le_ofReal (norm_add_le a b)).trans_eq
              (ENNReal.ofReal_add (norm_nonneg a) (norm_nonneg b)))
      _ ≤ (choiJoWeight x + (ε : ℝ≥0∞) / 2) + (choiJoWeight y + (ε : ℝ≥0∞) / 2) :=
          add_le_add ha_norm.le hb_norm.le
      _ = choiJoWeight x + choiJoWeight y + (ε : ℝ≥0∞) := by
          rw [show (choiJoWeight x + (ε : ℝ≥0∞) / 2) + (choiJoWeight y + (ε : ℝ≥0∞) / 2) =
            choiJoWeight x + choiJoWeight y + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) by ac_rfl,
            ENNReal.add_halves]
  · by_cases hr : r = 0; · subst hr; simp
    have hr_pos : 0 < r := pos_iff_ne_zero.mpr hr
    refine le_antisymm (choiJoWeight_smul_le hr_pos x) ?_
    have hinv := choiJoWeight_smul_le (inv_pos.mpr hr_pos) ((r : ℂ) • x)
    rw [smul_smul, show ((r⁻¹ : ℝ≥0) : ℂ) * (r : ℂ) = 1 by
      push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hr), one_smul] at hinv
    calc (r : ℝ≥0∞) * choiJoWeight x
        ≤ (r : ℝ≥0∞) * (((r⁻¹ : ℝ≥0) : ℝ≥0∞) * choiJoWeight ((r : ℂ) • x)) := by gcongr
      _ = choiJoWeight ((r : ℂ) • x) := by
          rw [← mul_assoc, show (r : ℝ≥0∞) * ((r⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 by
            exact_mod_cast mul_inv_cancel₀ hr, one_mul]

/-! ### Preservation of Directed Suprema -/

private lemma summable_norm_lp_one' (b : lp (fun _ : ℕ ↦ ℂ) 1) :
    Summable (fun k : ℕ ↦ ‖b k‖) := (lp.hasSum_norm_one b).summable
private lemma norm_lp_one_eq_tsum' (b : lp (fun _ : ℕ ↦ ℂ) 1) :
    ‖b‖ = ∑' k : ℕ, ‖b k‖ := (lp.hasSum_norm_one b).tsum_eq.symm
private lemma norm_eq_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hz
  exact (congrArg norm (Complex.ext rfl him : (z.re : ℂ) = z).symm).trans
    (by rw [Complex.norm_real, Real.norm_of_nonneg hre])
private lemma tendsto_sum_finset {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (F : Finset ℕ) {f : ℕ → α → β} {g : ℕ → β}
    (hf : ∀ k ∈ F, Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun j ↦ ∑ k ∈ F, f k j) l (𝓝 (∑ k ∈ F, g k)) := by
  classical
  induction F using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private structure KelleyIdx (ι : Type*) (rNet : ι → ℕ → ℝ) (r : ℕ → ℝ) where
  idx : ι
  nbhd : Set (ℕ → ℝ)
  nbhd_mem : nbhd ∈ 𝓝 r
  mem_nbhd : rNet idx ∈ nbhd
private instance {ι : Type*} [Preorder ι] {rNet : ι → ℕ → ℝ} {r : ℕ → ℝ} :
    Preorder (KelleyIdx ι rNet r) where
  le p q := p.idx ≤ q.idx ∧ q.nbhd ⊆ p.nbhd
  le_refl _ := ⟨le_rfl, Set.Subset.rfl⟩
  le_trans _ _ _ hpq hqs := ⟨hpq.1.trans hqs.1, hqs.2.trans hpq.2⟩
private lemma exists_mem_of_clusterPt_map_atTop {ι α : Type*} [Preorder ι] [TopologicalSpace α]
    {f : ι → α} {r : α} (hcl : ClusterPt r (Filter.map f Filter.atTop)) {U : Set α}
    (hU : U ∈ 𝓝 r) (i₀ : ι) : ∃ i : ι, i₀ ≤ i ∧ f i ∈ U := by
  have himg : f '' Set.Ici i₀ ∈ Filter.map f Filter.atTop := Filter.mem_map.mpr
    (Filter.mem_of_superset (Filter.mem_atTop i₀) (Set.subset_preimage_image f _))
  have : (𝓝 r ⊓ Filter.map f Filter.atTop).NeBot := hcl
  obtain ⟨_, hyU, i, hi, rfl⟩ := Filter.nonempty_of_mem (Filter.inter_mem_inf hU himg)
  exact ⟨i, hi, hyU⟩

/-- Every norm-bounded net in the positive cone of $\ell^1(\mathbb{N})$ admits a Kelley subnet
converging weak$^*$ against every sequence $c \in c_0(\mathbb{N})$ to an element
$a \in \ell^1(\mathbb{N})^+$ of $\ell^1$-norm at most $C$. -/
theorem exists_weakStar_c0_subnet_of_norm_le.{u} {ι : Type u} [Nonempty ι] [Preorder ι]
    [IsDirected ι (· ≤ ·)] {C : ℝ} (hC : 0 ≤ C) (aNet : ι → lp (fun _ : ℕ ↦ ℂ) 1)
    (ha_pos : ∀ i k, 0 ≤ aNet i k) (ha_norm : ∀ i, ‖aNet i‖ ≤ C) :
    ∃ (J : Type u) (_ : Nonempty J) (_ : Preorder J) (_ : IsDirected J (· ≤ ·))
      (sub : J → ι) (a : lp (fun _ : ℕ ↦ ℂ) 1),
      Tendsto sub Filter.atTop Filter.atTop ∧ (∀ k, 0 ≤ a k) ∧ ‖a‖ ≤ C ∧
      ∀ c : ℕ → ℂ, Tendsto c Filter.atTop (𝓝 0) →
        Tendsto (fun j : J ↦ ∑' k : ℕ, c k * aNet (sub j) k)
          Filter.atTop (𝓝 (∑' k : ℕ, c k * a k)) := by
  let rNet : ι → ℕ → ℝ := fun i k ↦ (aNet i k).re
  have ha_eq : ∀ i k, aNet i k = (rNet i k : ℂ) := fun i k ↦
    Complex.ext rfl (Complex.nonneg_iff.mp (ha_pos i k)).2.symm
  have hr_nonneg : ∀ i k, 0 ≤ rNet i k := fun i k ↦ (Complex.nonneg_iff.mp (ha_pos i k)).1
  have hr_norm_eq : ∀ i k, ‖aNet i k‖ = rNet i k := fun i k ↦ norm_eq_re_of_nonneg (ha_pos i k)
  have hr_le_C : ∀ i k, rNet i k ≤ C := fun i k ↦ by
    rw [← hr_norm_eq i k]
    exact ((summable_norm_lp_one' (aNet i)).le_tsum k fun _ _ ↦ norm_nonneg _).trans
      ((norm_lp_one_eq_tsum' (aNet i)).symm ▸ ha_norm i)
  have hK : IsCompact (Set.pi Set.univ fun _ : ℕ ↦ Set.Icc (0 : ℝ) C) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have : (Filter.map rNet (Filter.atTop : Filter ι)).NeBot := Filter.map_neBot
  have hmap_le : Filter.map rNet (Filter.atTop : Filter ι) ≤
      𝓟 (Set.pi Set.univ fun _ : ℕ ↦ Set.Icc (0 : ℝ) C) := Filter.le_principal_iff.mpr
    (Filter.mem_map.mpr (Filter.Eventually.of_forall fun i k _ ↦ ⟨hr_nonneg i k, hr_le_C i k⟩))
  obtain ⟨r, hrK, hcl⟩ := hK.exists_clusterPt hmap_le
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ (hrK k trivial).1
  let J : Type u := KelleyIdx ι rNet r
  let i₀ : ι := Classical.arbitrary ι
  have hJ_ne : Nonempty J := ⟨⟨i₀, Set.univ, Filter.univ_mem, trivial⟩⟩
  have hJ_dir : IsDirected J (· ≤ ·) := ⟨fun p₁ p₂ ↦ by
    obtain ⟨m, hm₁, hm₂⟩ := directed_of (· ≤ ·) p₁.idx p₂.idx
    obtain ⟨i, hmi, hiU⟩ :=
      exists_mem_of_clusterPt_map_atTop hcl (Filter.inter_mem p₁.nbhd_mem p₂.nbhd_mem) m
    exact ⟨⟨i, p₁.nbhd ∩ p₂.nbhd, Filter.inter_mem p₁.nbhd_mem p₂.nbhd_mem, hiU⟩,
      ⟨hm₁.trans hmi, Set.inter_subset_left⟩, ⟨hm₂.trans hmi, Set.inter_subset_right⟩⟩⟩
  let sub : J → ι := KelleyIdx.idx
  have hsub_cof : Tendsto sub Filter.atTop Filter.atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨b, Set.univ, Filter.univ_mem, trivial⟩, fun _ hj ↦ hj.1⟩
  have hr_tend : Tendsto (fun j : J ↦ rNet (sub j)) Filter.atTop (𝓝 r) := by
    rw [tendsto_nhds]; intro U hUo hrU
    obtain ⟨i, _, hiU⟩ := exists_mem_of_clusterPt_map_atTop hcl (hUo.mem_nhds hrU) i₀
    exact Filter.eventually_atTop.mpr ⟨⟨i, U, hUo.mem_nhds hrU, hiU⟩, fun j hj ↦ hj.2 j.mem_nbhd⟩
  have hr_coord : ∀ k : ℕ, Tendsto (fun j : J ↦ rNet (sub j) k) Filter.atTop (𝓝 (r k)) :=
    tendsto_pi_nhds.mp hr_tend
  have hfin_le : ∀ F : Finset ℕ, ∑ k ∈ F, r k ≤ C := fun F ↦
    le_of_tendsto' (tendsto_sum_finset F fun k _ ↦ hr_coord k) fun j ↦
      (Finset.sum_congr rfl fun k _ ↦ (hr_norm_eq _ k).symm).trans_le
        (((summable_norm_lp_one' (aNet (sub j))).sum_le_tsum F fun _ _ ↦ norm_nonneg _).trans
          ((norm_lp_one_eq_tsum' (aNet (sub j))).symm ▸ ha_norm (sub j)))
  have hr_sum : Summable r := summable_of_sum_le hr0 hfin_le
  let a : lp (fun _ : ℕ ↦ ℂ) 1 := ⟨fun k ↦ (r k : ℂ), by
    apply memℓp_gen; simpa [Complex.norm_real, Real.norm_of_nonneg (hr0 _)] using hr_sum⟩
  have ha_pos' : ∀ k, 0 ≤ a k := fun k ↦ Complex.nonneg_iff.mpr ⟨hr0 k, rfl⟩
  have ha_norm' : ‖a‖ ≤ C := by
    rw [norm_lp_one_eq_tsum', show (fun k : ℕ ↦ ‖a k‖) = r from funext fun k ↦ by
      change ‖(r k : ℂ)‖ = r k; rw [Complex.norm_real, Real.norm_of_nonneg (hr0 k)]]
    exact le_of_tendsto' hr_sum.hasSum hfin_le
  refine ⟨J, hJ_ne, inferInstance, hJ_dir, sub, a, hsub_cof, ha_pos', ha_norm', fun c hc ↦ ?_⟩
  have hc_summable : ∀ b : lp (fun _ : ℕ ↦ ℂ) 1, Summable (fun k : ℕ ↦ c k * b k) := fun b ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc 1 zero_lt_one
    refine Summable.of_norm_bounded
        ((summable_norm_lp_one' b).mul_left (max 1 (∑ k ∈ Finset.range N, ‖c k‖))) fun k ↦ ?_
    rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hk : k < N
    · exact (Finset.single_le_sum (fun m _ ↦ norm_nonneg (c m))
        (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
    · have hd := hN k (Nat.le_of_not_lt hk); rw [dist_zero_right] at hd
      exact hd.le.trans (le_max_left _ _)
  rw [Metric.tendsto_nhds]; intro ε hε
  have hC1_pos : 0 < C + 1 := by linarith
  let δ : ℝ := ε / (4 * (C + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc δ hδ
  have htail_le : ∀ b : lp (fun _ : ℕ ↦ ℂ) 1, ‖b‖ ≤ C →
      ‖∑' k : ℕ, c (k + N) * b (k + N)‖ ≤ ε / 4 := fun b hbC ↦ by
    have hbd : ∀ k : ℕ, ‖c (k + N) * b (k + N)‖ ≤ δ * ‖b (k + N)‖ := fun k ↦ by
      rw [norm_mul]; have hd := hN (k + N) (by omega); rw [dist_zero_right] at hd
      exact mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)
    have hsb_dom := ((summable_norm_lp_one' b).comp_injective (add_left_injective N)).mul_left δ
    have hsb := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsb_dom
    have htsum_tail : ∑' k : ℕ, ‖b (k + N)‖ ≤ ‖b‖ := by
      rw [norm_lp_one_eq_tsum' b, ← (summable_norm_lp_one' b).sum_add_tsum_nat_add N]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    calc ‖∑' k : ℕ, c (k + N) * b (k + N)‖
        ≤ ∑' k : ℕ, δ * ‖b (k + N)‖ :=
          (norm_tsum_le_tsum_norm hsb).trans (Summable.tsum_le_tsum hbd hsb hsb_dom)
      _ = δ * ∑' k : ℕ, ‖b (k + N)‖ := tsum_mul_left
      _ ≤ δ * (C + 1) := mul_le_mul_of_nonneg_left (htsum_tail.trans (by linarith)) hδ.le
      _ = ε / 4 := by dsimp [δ]; field_simp
  have hfin_tend : Tendsto (fun j : J ↦ ∑ k ∈ Finset.range N, c k * aNet (sub j) k)
      Filter.atTop (𝓝 (∑ k ∈ Finset.range N, c k * a k)) :=
    tendsto_sum_finset (Finset.range N) fun k _ ↦
      (((continuous_const.mul Complex.continuous_ofReal).tendsto (r k)).comp (hr_coord k)).congr
        fun j ↦ by dsimp; rw [ha_eq (sub j) k]
  filter_upwards [Metric.tendsto_nhds.mp hfin_tend (ε / 2) (half_pos hε)] with j hj
  rw [dist_eq_norm] at hj ⊢
  rw [← (hc_summable (aNet (sub j))).sum_add_tsum_nat_add N,
    ← (hc_summable a).sum_add_tsum_nat_add N,
    show ((∑ k ∈ Finset.range N, c k * aNet (sub j) k) +
        ∑' k : ℕ, c (k + N) * aNet (sub j) (k + N)) -
      ((∑ k ∈ Finset.range N, c k * a k) + ∑' k : ℕ, c (k + N) * a (k + N)) =
      ((∑ k ∈ Finset.range N, c k * aNet (sub j) k) - ∑ k ∈ Finset.range N, c k * a k) +
      ((∑' k : ℕ, c (k + N) * aNet (sub j) (k + N)) - ∑' k : ℕ, c (k + N) * a (k + N)) by ring]
  linarith [htail_le (aNet (sub j)) (ha_norm (sub j)), htail_le a ha_norm',
    norm_add_le ((∑ k ∈ Finset.range N, c k * aNet (sub j) k) - ∑ k ∈ Finset.range N, c k * a k)
      ((∑' k : ℕ, c (k + N) * aNet (sub j) (k + N)) - ∑' k : ℕ, c (k + N) * a (k + N)),
    norm_sub_le (∑' k : ℕ, c (k + N) * aNet (sub j) (k + N)) (∑' k : ℕ, c (k + N) * a (k + N))]

private lemma inner_projTail_qGen_projTail (k : ℕ) (u v : H₀) :
    ⟪u, (projTail ∘L qGen (k + 1) ∘L projTail) v⟫_ℂ = starRingEnd ℂ (u (k + 1)) * v (k + 1) := by
  have hz : ∀ w : H₀, projTail w 0 = 0 := fun w ↦ by
    rw [projTail_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, basisVec_apply]
    simp
  have hs : ∀ w : H₀, projTail w (k + 1) = w (k + 1) := fun w ↦ by
    rw [projTail_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, basisVec_apply]
    simp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left projTail, ← ContinuousLinearMap.star_eq_adjoint,
    isSelfAdjoint_projTail.star_eq, inner_qGen_apply, hz, hz, hs, hs, zero_add, zero_add,
    mul_comm]
private lemma norm_sq_eq_tsum_H₀ (v : H₀) : ‖v‖ ^ 2 = ∑' i : ℕ, ‖v i‖ ^ 2 := by
  have hnorm := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hnorm
  rw [hnorm, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity)]; norm_num
private lemma summable_norm_sq_H₀ (v : H₀) : Summable (fun i : ℕ ↦ ‖v i‖ ^ 2) := by
  simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
    (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
private lemma sum_norm_sq_succ_le (v : H₀) (F : Finset ℕ) :
    ∑ k ∈ F, ‖v (k + 1)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [norm_sq_eq_tsum_H₀, ← (summable_norm_sq_H₀ v).sum_add_tsum_nat_add 1]
  exact (((summable_norm_sq_H₀ v).comp_injective (add_left_injective 1)).sum_le_tsum F
    fun _ _ ↦ sq_nonneg _).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
private lemma summable_diag_ultraweak_weight (ξ η : lp (fun _ : ℕ ↦ H₀) 2) :
    Summable (fun k : ℕ ↦ ‖∑' m : ℕ, starRingEnd ℂ (η m (k + 1)) * ξ m (k + 1)‖) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsη : Summable (fun m : ℕ ↦ ‖η m‖ ^ 2) := by
    simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using (lp.memℓp η).summable h2
  have hsξ : Summable (fun m : ℕ ↦ ‖ξ m‖ ^ 2) := by
    simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using (lp.memℓp ξ).summable h2
  have hdom := (hsη.add hsξ).div_const 2
  have hsm_bound : ∀ k : ℕ,
      Summable (fun m : ℕ ↦ ‖starRingEnd ℂ (η m (k + 1)) * ξ m (k + 1)‖) := fun k ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom
    rw [norm_mul, RingHomIsometric.norm_map]
    nlinarith [sq_nonneg (‖η m (k + 1)‖ - ‖ξ m (k + 1)‖),
      (by simpa using sum_norm_sq_succ_le (η m) {k} : ‖η m (k + 1)‖ ^ 2 ≤ ‖η m‖ ^ 2),
      (by simpa using sum_norm_sq_succ_le (ξ m) {k} : ‖ξ m (k + 1)‖ ^ 2 ≤ ‖ξ m‖ ^ 2)]
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (c := ∑' m : ℕ, (‖η m‖ ^ 2 + ‖ξ m‖ ^ 2) / 2) fun F ↦ ?_
  calc ∑ k ∈ F, ‖∑' m : ℕ, starRingEnd ℂ (η m (k + 1)) * ξ m (k + 1)‖
      ≤ ∑' m : ℕ, ∑ k ∈ F, ‖starRingEnd ℂ (η m (k + 1)) * ξ m (k + 1)‖ :=
        (Finset.sum_le_sum fun k _ ↦ norm_tsum_le_tsum_norm (hsm_bound k)).trans_eq
          (Summable.tsum_finsetSum fun k _ ↦ hsm_bound k).symm
    _ ≤ ∑' m : ℕ, (‖η m‖ ^ 2 + ‖ξ m‖ ^ 2) / 2 := by
        refine Summable.tsum_le_tsum (fun m ↦ ?_) (summable_sum fun k _ ↦ hsm_bound k) hdom
        have hstep : ∑ k ∈ F, ‖starRingEnd ℂ (η m (k + 1)) * ξ m (k + 1)‖ ≤
            ∑ k ∈ F, (‖η m (k + 1)‖ ^ 2 + ‖ξ m (k + 1)‖ ^ 2) / 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul, RingHomIsometric.norm_map]
          nlinarith [sq_nonneg (‖η m (k + 1)‖ - ‖ξ m (k + 1)‖)]
        rw [← Finset.sum_div, Finset.sum_add_distrib] at hstep
        linarith [sum_norm_sq_succ_le (η m) F, sum_norm_sq_succ_le (ξ m) F]
private lemma inner_ampliation_projTail_qSeriesCLM (ξ η : lp (fun _ : ℕ ↦ H₀) 2)
    (b : lp (fun _ : ℕ ↦ ℂ) 1) :
    ⟪η, lp.ampliation ℕ 2 (projTail ∘L qSeriesCLM b ∘L projTail) ξ⟫_ℂ =
      ∑' k : ℕ, (∑' m : ℕ, starRingEnd ℂ (η m (k + 1)) * ξ m (k + 1)) * b k := by
  let Φ : (H₀ →L[ℂ] H₀) →+ ℂ :=
    { toFun := fun T ↦ ⟪η, lp.ampliation ℕ 2 (projTail ∘L T ∘L projTail) ξ⟫_ℂ
      map_zero' := by simp
      map_add' := fun S T ↦ by simp [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp] }
  have hΦ_cont : Continuous Φ := (innerSL ℂ η).continuous.comp
    ((ContinuousLinearMap.apply ℂ (lp (fun _ : ℕ ↦ H₀) 2) ξ).continuous.comp
      ((lp.ampliation ℕ 2 (X := H₀) (Y := H₀) (𝕜 := ℂ)).continuous.comp
        ((continuous_const.mul continuous_id).mul continuous_const :
          Continuous fun T : H₀ →L[ℂ] H₀ ↦ projTail * T * projTail)))
  have hsum := (summable_smul_qGen b).hasSum.map Φ hΦ_cont
  rw [← qSeriesCLM_apply] at hsum
  rw [show ⟪η, lp.ampliation ℕ 2 (projTail ∘L qSeriesCLM b ∘L projTail) ξ⟫_ℂ = Φ (qSeriesCLM b)
    from rfl, ← hsum.tsum_eq]
  refine tsum_congr fun k ↦ ?_; dsimp only [Function.comp_def]
  have hterm : Φ (b k • qGen (k + 1)) = b k * Φ (qGen (k + 1)) := by
    change ⟪η, lp.ampliation ℕ 2 (projTail ∘L (b k • qGen (k + 1)) ∘L projTail) ξ⟫_ℂ = _
    rw [show projTail ∘L (b k • qGen (k + 1)) ∘L projTail =
        b k • (projTail ∘L qGen (k + 1) ∘L projTail) by ext v; simp,
      map_smul, smul_apply, inner_smul_right]; rfl
  rw [hterm, mul_comm (b k)]; congr 1
  change ⟪η, lp.ampliation ℕ 2 (projTail ∘L qGen (k + 1) ∘L projTail) ξ⟫_ℂ = _
  rw [lp.inner_ampliation_apply]
  exact tsum_congr fun m ↦ inner_projTail_qGen_projTail k (η m) (ξ m)

/-- Weak$^*$ ($c_0(\mathbb{N})^*$) convergence `bNet → b` in $\ell^1(\mathbb{N})$ implies
ultraweak convergence of `projTail ∘L qSeriesCLM (bNet j) ∘L projTail` to
`projTail ∘L qSeriesCLM b ∘L projTail`. -/
theorem tendsto_ultraweak_projTail_qSeriesCLM {J : Type*} {l : Filter J}
    (bNet : J → lp (fun _ : ℕ ↦ ℂ) 1) (b : lp (fun _ : ℕ ↦ ℂ) 1)
    (hw : ∀ c : ℕ → ℂ, Tendsto c Filter.atTop (𝓝 0) →
      Tendsto (fun j : J ↦ ∑' k : ℕ, c k * bNet j k) l (𝓝 (∑' k : ℕ, c k * b k))) :
    Tendsto (fun j : J ↦ VonNeumannAlgebra.Ultraweak.ofElem
        (⟨projTail ∘L qSeriesCLM (bNet j) ∘L projTail, VonNeumannAlgebra.mem_top⟩ :
          (⊤ : VonNeumannAlgebra H₀))) l
      (𝓝 (VonNeumannAlgebra.Ultraweak.ofElem
        ⟨projTail ∘L qSeriesCLM b ∘L projTail, VonNeumannAlgebra.mem_top⟩)) := by
  rw [VonNeumannAlgebra.Ultraweak.isInducing_toUltraweakCLM.tendsto_nhds_iff,
    ContinuousLinearMapUltraweak.tendsto_iff_forall_inner_ampliation_apply_tendsto]; intro ξ η
  simp only [Function.comp_apply, VonNeumannAlgebra.Ultraweak.toUltraweakCLM_apply,
    inner_ampliation_projTail_qSeriesCLM]
  exact hw _ (tendsto_zero_iff_norm_tendsto_zero.mpr
    (summable_diag_ultraweak_weight ξ η).tendsto_atTop_zero)

/-- Approximating vector sequence $\xi_n = \xi - \eta_n \in H_0$. -/
noncomputable def xiSeq (ξ : H₀) (n : ℕ) : H₀ := ξ - etaVec n
/-- Unapplied definitional equality for `xiSeq`. -/
theorem xiSeq_def : xiSeq = fun (ξ : H₀) (n : ℕ) ↦ ξ - etaVec n := by rfl
/-- Pointwise evaluation formula for `xiSeq`. -/
@[simp] theorem xiSeq_apply (ξ : H₀) (n : ℕ) : xiSeq ξ n = ξ - etaVec n := by rfl

/-- When `⟪ε₀, ξ⟫ = 1`, every `xiSeq ξ n` lies in the range of `projTail`. -/
theorem projTail_xiSeq {ξ : H₀} (hξ : ⟪basisVec 0, ξ⟫_ℂ = 1) (n : ℕ) :
    projTail (xiSeq ξ n) = xiSeq ξ n := by
  have hξ0 : ξ 0 = 1 := by simpa using hξ
  rw [projTail_apply, show xiSeq ξ n 0 = 0 by
    rw [xiSeq_apply, lp.coeFn_sub, Pi.sub_apply, hξ0, etaVec_apply_zero, sub_self],
    zero_smul, sub_zero]

/-- For a positive operator `B ≥ 0` on a complex Hilbert space `H`,
`‖CFC.sqrt B v‖ ^ 2 = (⟪v, B v⟫_ℂ).re`. -/
theorem norm_sq_cfc_sqrt_eq_re_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} (hB : 0 ≤ B) (v : H) :
    ‖CFC.sqrt B v‖ ^ 2 = (⟪v, B v⟫_ℂ).re := by
  set R : H →L[ℂ] H := CFC.sqrt B
  have hRsa : IsSelfAdjoint R := (CFC.sqrt_nonneg B).isSelfAdjoint
  have hRR : R ∘L R = B := CFC.sqrt_mul_sqrt_self B hB
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hRsa.star_eq, ← ContinuousLinearMap.comp_apply, hRR]
  rfl
private lemma tendsto_re_inner_sub_of_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} (hB : 0 ≤ B) (η : ℕ → H)
    (hη : Tendsto (fun n : ℕ ↦ (⟪η n, B (η n)⟫_ℂ).re) Filter.atTop (𝓝 0)) (ξ : H) :
    Tendsto (fun n : ℕ ↦ (⟪ξ - η n, B (ξ - η n)⟫_ℂ).re) Filter.atTop (𝓝 (⟪ξ, B ξ⟫_ℂ).re) := by
  set R : H →L[ℂ] H := CFC.sqrt B
  have hsq : Tendsto (fun n : ℕ ↦ ‖R (η n)‖ ^ 2) Filter.atTop (𝓝 0) := by
    simpa only [R, norm_sq_cfc_sqrt_eq_re_inner hB] using hη
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq; rw [Real.sqrt_zero] at hsqrt
  have hRη : Tendsto (fun n : ℕ ↦ R (η n)) Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _))
  have hRξ : Tendsto (fun n : ℕ ↦ R (ξ - η n)) Filter.atTop (𝓝 (R ξ)) := by
    simpa only [sub_zero, map_sub] using (tendsto_const_nhds (x := R ξ)).sub hRη
  have hcont : Continuous (fun w : H ↦ ‖w‖ ^ 2) := continuous_norm.pow 2
  rw [← norm_sq_cfc_sqrt_eq_re_inner hB ξ]
  exact ((hcont.tendsto (R ξ)).comp hRξ).congr fun n ↦ norm_sq_cfc_sqrt_eq_re_inner hB (ξ - η n)

/-- If `B ≥ 0` and `(⟪η_n, B η_n⟫).re → 0`, then `(⟪ξ_n, B ξ_n⟫).re → (⟪ξ, B ξ⟫).re`. -/
theorem tendsto_re_inner_xiSeq {B : H₀ →L[ℂ] H₀} (hB : 0 ≤ B)
    (hη : Tendsto (fun n : ℕ ↦ (⟪etaVec n, B (etaVec n)⟫_ℂ).re) Filter.atTop (𝓝 0)) (ξ : H₀) :
    Tendsto (fun n : ℕ ↦ (⟪xiSeq ξ n, B (xiSeq ξ n)⟫_ℂ).re) Filter.atTop (𝓝 (⟪ξ, B ξ⟫_ℂ).re) := by
  simpa only [xiSeq_apply] using tendsto_re_inner_sub_of_tendsto_zero hB etaVec hη ξ

private lemma le_iff_re_inner_le_clm {A B : H₀ →L[ℂ] H₀}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A ≤ B ↔ ∀ ξ : H₀, (⟪ξ, A ξ⟫_ℂ).re ≤ (⟪ξ, B ξ⟫_ℂ).re := by
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨fun h ξ ↦ ?_, fun h ↦ ?_⟩
  · have h0 := h.re_inner_nonneg_right ξ
    rwa [RCLike.re_to_complex, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] at h0
  · rw [ContinuousLinearMap.isPositive_def']; refine ⟨hB.sub hA, fun ξ ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, ← Complex.conj_re,
      inner_conj_symm, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg]; exact h ξ
private lemma isSelfAdjoint_projTail_comp (A : H₀ →L[ℂ] H₀) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (projTail ∘L A ∘L projTail) := by
  change star (projTail * A * projTail) = projTail * A * projTail
  rw [star_mul, star_mul, isSelfAdjoint_projTail.star_eq, hA.star_eq, mul_assoc]
private lemma re_inner_projTail_comp (A : H₀ →L[ℂ] H₀) (v : H₀) :
    (⟪v, (projTail ∘L A ∘L projTail) v⟫_ℂ).re = (⟪projTail v, A (projTail v)⟫_ℂ).re := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left projTail,
    ← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_projTail.star_eq]
private lemma le_qSeriesCLM_of_cofinal_ultraweak {ι J : Type*} [Preorder ι]
    [Nonempty J] [Preorder J] [IsDirected J (· ≤ ·)]
    {x : ι → (⊤ : VonNeumannAlgebra H₀)} (hx_pos : ∀ i, 0 ≤ x i) (hx_mono : Monotone x)
    {aNet : ι → lp (fun _ : ℕ ↦ ℂ) 1} (haNet_pos : ∀ i k, 0 ≤ aNet i k)
    (haNet_le : ∀ i, (x i : H₀ →L[ℂ] H₀) ≤ qSeriesCLM (aNet i))
    {sub : J → ι} (hsub_cof : Tendsto sub Filter.atTop Filter.atTop)
    {a : lp (fun _ : ℕ ↦ ℂ) 1} (ha_pos : ∀ k, 0 ≤ a k)
    (hdiag_uw : Tendsto (fun j : J ↦ VonNeumannAlgebra.Ultraweak.ofElem
        (⟨projTail ∘L qSeriesCLM (aNet (sub j)) ∘L projTail, VonNeumannAlgebra.mem_top⟩ :
          (⊤ : VonNeumannAlgebra H₀))) Filter.atTop
      (𝓝 (VonNeumannAlgebra.Ultraweak.ofElem
        ⟨projTail ∘L qSeriesCLM a ∘L projTail, VonNeumannAlgebra.mem_top⟩)))
    (i : ι) : (x i : H₀ →L[ℂ] H₀) ≤ qSeriesCLM a := by
  have hi_pos : (0 : H₀ →L[ℂ] H₀) ≤ (x i : H₀ →L[ℂ] H₀) := Subtype.coe_le_coe.mpr (hx_pos i)
  have hi_sa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hi_pos).isSelfAdjoint
  have hqa_sa := isSelfAdjoint_qSeriesCLM ha_pos
  have hcomp_le : projTail ∘L (x i : H₀ →L[ℂ] H₀) ∘L projTail ≤
      projTail ∘L qSeriesCLM a ∘L projTail := by
    rw [le_iff_re_inner_le_clm (isSelfAdjoint_projTail_comp _ hi_sa)
      (isSelfAdjoint_projTail_comp _ hqa_sa)]; intro v
    have hcont : Continuous (fun y : VonNeumannAlgebra.Ultraweak (⊤ : VonNeumannAlgebra H₀) ↦
        (⟪v, (y.toElem : H₀ →L[ℂ] H₀) v⟫_ℂ).re) :=
      Complex.continuous_re.comp ((ContinuousLinearMapWOT.continuous_inner_apply continuous_id
        v v).comp (ContinuousLinearMapUltraweak.continuous_toWOT.comp
          VonNeumannAlgebra.Ultraweak.isInducing_toUltraweakCLM.continuous))
    refine ge_of_tendsto ((hcont.tendsto _).comp hdiag_uw) ?_
    filter_upwards [hsub_cof.eventually (Filter.eventually_ge_atTop i)] with j hj
    dsimp only [Function.comp_apply]; rw [re_inner_projTail_comp, re_inner_projTail_comp]
    exact (le_iff_re_inner_le_clm hi_sa (isSelfAdjoint_qSeriesCLM (haNet_pos (sub j)))).mp
      ((Subtype.coe_le_coe.mpr (hx_mono hj)).trans (haNet_le (sub j))) (projTail v)
  rw [le_iff_re_inner_le_clm hi_sa hqa_sa]
  have hunit : ∀ ξ : H₀, ⟪basisVec 0, ξ⟫_ℂ = 1 →
      (⟪ξ, (x i : H₀ →L[ℂ] H₀) ξ⟫_ℂ).re ≤ (⟪ξ, qSeriesCLM a ξ⟫_ℂ).re := fun ξ hξ ↦ by
    have hη_i : Tendsto (fun n : ℕ ↦ (⟪etaVec n, (x i : H₀ →L[ℂ] H₀) (etaVec n)⟫_ℂ).re)
        Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_re_inner_qSeriesCLM_etaVec (haNet_pos i))
        (fun n ↦ by
          have hre := (ContinuousLinearMap.nonneg_iff_isPositive.mp hi_pos).re_inner_nonneg_right
            (etaVec n); rwa [RCLike.re_to_complex] at hre)
        (fun n ↦ (le_iff_re_inner_le_clm hi_sa
          (isSelfAdjoint_qSeriesCLM (haNet_pos i))).mp (haNet_le i) (etaVec n))
    refine le_of_tendsto_of_tendsto' (tendsto_re_inner_xiSeq hi_pos hη_i ξ)
      (tendsto_re_inner_xiSeq (qSeriesCLM_nonneg ha_pos)
        (tendsto_re_inner_qSeriesCLM_etaVec ha_pos) ξ) fun n ↦ ?_
    have hcn := (le_iff_re_inner_le_clm (isSelfAdjoint_projTail_comp _ hi_sa)
      (isSelfAdjoint_projTail_comp _ hqa_sa)).mp hcomp_le (xiSeq ξ n)
    rwa [re_inner_projTail_comp, re_inner_projTail_comp, projTail_xiSeq hξ n] at hcn
  intro ξ
  by_cases hξ0 : ξ 0 = 0
  · have hcξ := (le_iff_re_inner_le_clm (isSelfAdjoint_projTail_comp _ hi_sa)
      (isSelfAdjoint_projTail_comp _ hqa_sa)).mp hcomp_le ξ
    rwa [re_inner_projTail_comp, re_inner_projTail_comp,
      show projTail ξ = ξ by rw [projTail_apply, hξ0, zero_smul, sub_zero]] at hcξ
  · let ξ' : H₀ := (ξ 0)⁻¹ • ξ
    have hξ' : ⟪basisVec 0, ξ'⟫_ℂ = 1 := by rw [inner_basisVec_left]; exact inv_mul_cancel₀ hξ0
    have hξ_eq : ξ = (ξ 0) • ξ' := by dsimp [ξ']; rw [smul_smul, mul_inv_cancel₀ hξ0, one_smul]
    have hscale : ∀ T : H₀ →L[ℂ] H₀, (⟪ξ, T ξ⟫_ℂ).re = ‖ξ 0‖ ^ 2 * (⟪ξ', T ξ'⟫_ℂ).re := fun T ↦ by
      conv_lhs => rw [hξ_eq]
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
        show starRingEnd ℂ (ξ 0) * ξ 0 = ((‖ξ 0‖ ^ 2 : ℝ) : ℂ) by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq],
        Complex.re_ofReal_mul]
    rw [hscale (x i : H₀ →L[ℂ] H₀), hscale (qSeriesCLM a)]
    exact mul_le_mul_of_nonneg_left (hunit ξ' hξ') (sq_nonneg _)

/-- `choiJoWeight` preserves directed suprema on $\mathcal{B}(H_0)_+$. -/
theorem preservesDirectedSuprema_choiJoWeight :
    (⊤ : VonNeumannAlgebra H₀).PreservesDirectedSuprema choiJoWeight := by
  rw [VonNeumannAlgebra.preservesDirectedSuprema_iff]; intro S xSup hne hpos hdir hlub
  refine le_antisymm ?_
    (iSup_le fun s ↦ isSubadditiveWeight_choiJoWeight.mono (hpos s.1 s.2) (hlub.1 s.2))
  set r_enn : ℝ≥0∞ := ⨆ s : ↥S, choiJoWeight s.1
  by_cases hr_top : r_enn = ⊤; · rw [hr_top]; exact le_top
  have : Nonempty ↥S := hne.coe_sort
  have : IsDirected ↥S (· ≤ ·) := ⟨fun u v ↦ by
    obtain ⟨w, hwS, huw, hvw⟩ := hdir u.1 u.2 v.1 v.2; exact ⟨⟨w, hwS⟩, huw, hvw⟩⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let C : ℝ := r_enn.toReal + (ε : ℝ)
  have hC_ofReal : ENNReal.ofReal C = r_enn + (ε : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ε.coe_nonneg, ENNReal.ofReal_toReal hr_top,
      ENNReal.ofReal_coe_nnreal]
  have hex_a : ∀ s : ↥S, ∃ a : lp (fun _ : ℕ ↦ ℂ) 1,
      (∀ k, 0 ≤ a k) ∧ (s.1 : H₀ →L[ℂ] H₀) ≤ qSeriesCLM a ∧ ‖a‖ ≤ C := fun s ↦ by
    obtain ⟨a, ha_pos, hsa, ha_norm⟩ := exists_lt_of_choiJoWeight_lt
      ((le_iSup (fun t : ↥S ↦ choiJoWeight t.1) s).trans_lt
        (ENNReal.lt_add_right hr_top (by positivity : (ε : ℝ≥0∞) ≠ 0)))
    rw [← hC_ofReal] at ha_norm
    exact ⟨a, ha_pos, hsa,
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg a)).mp ha_norm).le⟩
  choose aNet haNet_pos haNet_le haNet_norm using hex_a
  obtain ⟨J, hJ_ne, hJ_pre, hJ_dir, sub, a, hsub_cof, ha_pos, ha_norm, hw⟩ :=
    exists_weakStar_c0_subnet_of_norm_le (add_nonneg ENNReal.toReal_nonneg ε.coe_nonneg)
      aNet haNet_pos haNet_norm
  have hs_le_qa : ∀ s : ↥S, s.1 ≤ (⟨qSeriesCLM a, VonNeumannAlgebra.mem_top⟩ :
      (⊤ : VonNeumannAlgebra H₀)) := fun s ↦
    Subtype.coe_le_coe.mp (@le_qSeriesCLM_of_cofinal_ultraweak ↥S J _ hJ_ne hJ_pre hJ_dir
      Subtype.val (fun t ↦ hpos t.1 t.2) (fun _ _ h ↦ h) aNet haNet_pos haNet_le sub hsub_cof
      a ha_pos (tendsto_ultraweak_projTail_qSeriesCLM (fun j : J ↦ aNet (sub j)) a hw) s)
  exact (choiJoWeight_le_of_le ha_pos (Subtype.coe_le_coe.mpr
    (hlub.2 fun t ht ↦ hs_le_qa ⟨t, ht⟩))).trans
      ((ENNReal.ofReal_le_ofReal ha_norm).trans_eq hC_ofReal)

/-! ### Failure of $\sigma$-Weak Lower Semi-Continuity -/

private lemma tendsto_coord_zero_H₀ (v : H₀) : Tendsto (fun n : ℕ ↦ v n) Filter.atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (summable_norm_sq_H₀ v).tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _))

/-- The sequence `qGen (n + 1)` converges ultraweakly ($\sigma$-weakly) to `1 - projTail` in
$\mathcal{B}(H_0)$ as `n → ∞`. -/
theorem tendsto_ultraweak_qGen_one_sub_projTail :
    Tendsto (fun n : ℕ ↦ VonNeumannAlgebra.Ultraweak.ofElem
        (⟨qGen (n + 1), VonNeumannAlgebra.mem_top⟩ : (⊤ : VonNeumannAlgebra H₀))) Filter.atTop
      (𝓝 (VonNeumannAlgebra.Ultraweak.ofElem ⟨1 - projTail, VonNeumannAlgebra.mem_top⟩)) := by
  rw [VonNeumannAlgebra.Ultraweak.isInducing_toUltraweakCLM.tendsto_nhds_iff]
  simp only [Function.comp_def]
  have hnorm : ∀ᶠ n : ℕ in Filter.atTop, ‖(VonNeumannAlgebra.Ultraweak.toUltraweakCLM
      (⊤ : VonNeumannAlgebra H₀) (VonNeumannAlgebra.Ultraweak.ofElem
        ⟨qGen (n + 1), VonNeumannAlgebra.mem_top⟩)).toCLM‖ ≤ (2 : ℝ) :=
    Filter.Eventually.of_forall fun n ↦ by
      change ‖qGen (n + 1)‖ ≤ 2; rw [norm_qGen (Nat.succ_ne_zero n)]
  rw [ContinuousLinearMapUltraweak.tendsto_iff_tendsto_toWOT_of_eventually_norm_le hnorm]
  simp only [VonNeumannAlgebra.Ultraweak.toUltraweakCLM_apply]
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]; intro ξ η
  change Tendsto (fun n : ℕ ↦ ⟪η, qGen (n + 1) ξ⟫_ℂ) Filter.atTop (𝓝 ⟪η, (1 - projTail) ξ⟫_ℂ)
  have hconj_η : Tendsto (fun n : ℕ ↦ starRingEnd ℂ (η 0 + η (n + 1))) Filter.atTop
      (𝓝 (starRingEnd ℂ (η 0))) := by
    simpa only [Function.comp_def, add_zero] using
      (Complex.continuous_conj.tendsto (η 0 + 0)).comp
        (tendsto_const_nhds.add ((tendsto_coord_zero_H₀ η).comp (tendsto_add_atTop_nat 1)))
  have hlim : Tendsto (fun n : ℕ ↦ (ξ 0 + ξ (n + 1)) * starRingEnd ℂ (η 0 + η (n + 1)))
      Filter.atTop (𝓝 (ξ 0 * starRingEnd ℂ (η 0))) := by
    simpa only [Function.comp_def, add_zero] using
      (tendsto_const_nhds.add ((tendsto_coord_zero_H₀ ξ).comp (tendsto_add_atTop_nat 1))).mul
        hconj_η
  rw [one_sub_projTail, InnerProductSpace.rankOne_apply, inner_smul_right, inner_basisVec_left,
    inner_basisVec_right]
  exact hlim.congr fun n ↦ (inner_qGen_apply (n + 1) η ξ).symm

/-- Upper bound `choiJoWeight ⟨qGen (n + 1), VonNeumannAlgebra.mem_top⟩ ≤ 1`. -/
theorem choiJoWeight_qGen_le_one (n : ℕ) :
    choiJoWeight ⟨qGen (n + 1), VonNeumannAlgebra.mem_top⟩ ≤ 1 := by
  let a : lp (fun _ : ℕ ↦ ℂ) 1 := lp.single 1 n (1 : ℂ)
  have ha_pos : ∀ k, 0 ≤ a k := fun k ↦ by
    simp only [a, lp.single_apply, Pi.single_apply]; split_ifs <;> simp
  exact (choiJoWeight_le_of_le ha_pos (by rw [qSeriesCLM_apply_single, one_smul])).trans_eq
    (by rw [lp.norm_single (zero_lt_one : (0 : ℝ≥0∞) < 1), norm_one, ENNReal.ofReal_one])

/-- Exact evaluation `choiJoWeight ⟨qGen (n + 1), VonNeumannAlgebra.mem_top⟩ = 1`. -/
@[simp] theorem choiJoWeight_qGen_eq_one (n : ℕ) :
    choiJoWeight ⟨qGen (n + 1), VonNeumannAlgebra.mem_top⟩ = 1 := by
  refine le_antisymm (choiJoWeight_qGen_le_one n) ?_
  rw [choiJoWeight_apply]; refine le_iInf fun a ↦ le_iInf fun ha_pos ↦ le_iInf fun hqa ↦ ?_
  have hre_le := (le_iff_re_inner_le_clm (isSelfAdjoint_qGen (n + 1))
    (isSelfAdjoint_qSeriesCLM ha_pos)).mp hqa (basisVec (n + 1))
  have hlhs : (⟪basisVec (n + 1), qGen (n + 1) (basisVec (n + 1))⟫_ℂ).re = 1 := by
    rw [re_inner_qGen_self, basisVec_apply, basisVec_apply]; simp
  have hrhs : (⟪basisVec (n + 1), qSeriesCLM a (basisVec (n + 1))⟫_ℂ).re = (a n).re := by
    rw [re_inner_qSeriesCLM_self ha_pos (basisVec (n + 1)), tsum_eq_single n]
    · rw [basisVec_apply, basisVec_apply]; simp
    · intro k hk; rw [basisVec_apply, basisVec_apply]; simp [hk]
  rw [hlhs, hrhs] at hre_le
  refine ENNReal.one_le_ofReal.mpr (hre_le.trans ?_)
  rw [← norm_eq_re_of_nonneg (ha_pos n), norm_lp_one_eq_tsum']
  exact (summable_norm_lp_one' a).le_tsum n fun _ _ ↦ norm_nonneg _

/-- For every `n : ℕ`, `(⟪η_n, (1 - projTail) η_n⟫).re = 1`. -/
theorem re_inner_one_sub_projTail_etaVec (n : ℕ) :
    (⟪etaVec n, (1 - projTail) (etaVec n)⟫_ℂ).re = 1 := by
  rw [one_sub_projTail, InnerProductSpace.rankOne_apply, inner_smul_right, inner_basisVec_left,
    inner_basisVec_right, etaVec_apply_zero]; simp

/-- No sequence `a ∈ ℓ¹(ℕ)⁺` satisfies `1 - projTail ≤ qSeriesCLM a`. -/
theorem not_exists_qSeriesCLM_ge_one_sub_projTail :
    ¬ ∃ a : lp (fun _ : ℕ ↦ ℂ) 1, (∀ k, 0 ≤ a k) ∧ 1 - projTail ≤ qSeriesCLM a := by
  rintro ⟨a, ha_pos, hle⟩
  have h1p_sa : IsSelfAdjoint (1 - projTail) := by
    rw [one_sub_projTail]; exact (InnerProductSpace.isPositive_rankOne_self _).isSelfAdjoint
  have h1_le : ∀ n : ℕ, (1 : ℝ) ≤ (⟪etaVec n, qSeriesCLM a (etaVec n)⟫_ℂ).re := fun n ↦ by
    have hre := (le_iff_re_inner_le_clm h1p_sa
      (isSelfAdjoint_qSeriesCLM ha_pos)).mp hle (etaVec n)
    rwa [re_inner_one_sub_projTail_etaVec] at hre
  linarith [ge_of_tendsto' (tendsto_re_inner_qSeriesCLM_etaVec ha_pos) h1_le]

/-- Evaluation `choiJoWeight ⟨1 - projTail, VonNeumannAlgebra.mem_top⟩ = ⊤`. -/
theorem choiJoWeight_one_sub_projTail :
    choiJoWeight ⟨1 - projTail, VonNeumannAlgebra.mem_top⟩ = ⊤ := by
  rw [choiJoWeight_apply, iInf_eq_top]
  exact fun a ↦ iInf_eq_top.mpr fun ha ↦ iInf_eq_top.mpr fun hle ↦
    False.elim (not_exists_qSeriesCLM_ge_one_sub_projTail ⟨a, ha, hle⟩)

/-- Strict lower semi-continuity failure along `qGen (n + 1) → 1 - projTail`:
`liminf_{n → ∞} φ(q_{n+1}) = 1 < ∞ = φ(1 - p)`. -/
theorem liminf_choiJoWeight_qGen_lt_one_sub_projTail :
    Filter.liminf
        (fun n : ℕ ↦ choiJoWeight ⟨qGen (n + 1), VonNeumannAlgebra.mem_top⟩) Filter.atTop <
      choiJoWeight ⟨1 - projTail, VonNeumannAlgebra.mem_top⟩ := by
  simp only [choiJoWeight_qGen_eq_one, choiJoWeight_one_sub_projTail, Filter.liminf_const]
  exact ENNReal.one_lt_top

/-- `choiJoWeight` is not $\sigma$-weakly lower semi-continuous on $\mathcal{B}(H_0)_+$. -/
theorem not_isSigmaWeaklyLowerSemicontinuous_choiJoWeight :
    ¬ (⊤ : VonNeumannAlgebra H₀).IsSigmaWeaklyLowerSemicontinuous choiJoWeight := fun hlsc ↦ by
  have hpos_q : ∀ n : ℕ,
      0 ≤ (⟨qGen (n + 1), VonNeumannAlgebra.mem_top⟩ : (⊤ : VonNeumannAlgebra H₀)) :=
    fun n ↦ Subtype.coe_le_coe.mp (nonneg_qGen (n + 1))
  have hpos_1p : 0 ≤ (⟨1 - projTail, VonNeumannAlgebra.mem_top⟩ : (⊤ : VonNeumannAlgebra H₀)) :=
    Subtype.coe_le_coe.mp (one_sub_projTail ▸ ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (InnerProductSpace.isPositive_rankOne_self (basisVec 0)))
  exact liminf_choiJoWeight_qGen_lt_one_sub_projTail.not_ge (hlsc.le_liminf
    (fun n : ℕ ↦ (⟨qGen (n + 1), VonNeumannAlgebra.mem_top⟩ : (⊤ : VonNeumannAlgebra H₀)))
    ⟨1 - projTail, VonNeumannAlgebra.mem_top⟩ hpos_q hpos_1p
    tendsto_ultraweak_qGen_one_sub_projTail)

/-! ### Intended-Domain Non-Vacuity and Main Theorem -/

/-- The model Hilbert space `H₀ = lp (fun _ : ℕ ↦ ℂ) 2` is separable. -/
theorem separableSpace_H₀ : TopologicalSpace.SeparableSpace H₀ := lp.separableSpace (by simp)
/-- The model Hilbert space `H₀ = lp (fun _ : ℕ ↦ ℂ) 2` is infinite-dimensional. -/
theorem not_finiteDimensional_H₀ : ¬ FiniteDimensional ℂ H₀ := fun hfd ↦ by
  let d : ℕ := Module.finrank ℂ H₀
  have hle := (orthonormal_basisVec.linearIndependent.comp (Fin.val : Fin (d + 1) → ℕ)
    Fin.val_injective).fintype_card_le_finrank; simp [d] at hle
/-- Concrete counterexample on `H₀ = lp (fun _ : ℕ ↦ ℂ) 2`: `choiJoWeight` is a subadditive weight
on $\mathcal{B}(H_0)$ that preserves directed suprema on $\mathcal{B}(H_0)_+$ but is not
$\sigma$-weakly lower semi-continuous. -/
theorem choiJoWeight_counterexample :
    (⊤ : VonNeumannAlgebra H₀).IsSubadditiveWeight choiJoWeight ∧
    (⊤ : VonNeumannAlgebra H₀).PreservesDirectedSuprema choiJoWeight ∧
    ¬ (⊤ : VonNeumannAlgebra H₀).IsSigmaWeaklyLowerSemicontinuous choiJoWeight :=
  ⟨isSubadditiveWeight_choiJoWeight, preservesDirectedSuprema_choiJoWeight,
    not_isSigmaWeaklyLowerSemicontinuous_choiJoWeight⟩
/-- On any separable infinite-dimensional complex Hilbert space `H`, there exists a subadditive
weight on $\mathcal{B}(H)$ that preserves directed suprema on $\mathcal{B}(H)_+$ but is not
$\sigma$-weakly lower semi-continuous. -/
theorem exists_subadditiveWeight_preservesDirectedSuprema_not_sigmaWeaklyLSC
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ φ : (⊤ : VonNeumannAlgebra H) → ℝ≥0∞,
      (⊤ : VonNeumannAlgebra H).IsSubadditiveWeight φ ∧
      (⊤ : VonNeumannAlgebra H).PreservesDirectedSuprema φ ∧
      ¬ (⊤ : VonNeumannAlgebra H).IsSigmaWeaklyLowerSemicontinuous φ := by
  obtain ⟨U⟩ :=
    VonNeumannAlgebra.exists_linearIsometryEquiv_lp_two_of_separable_infiniteDimensional H hinf
  let V : H₀ ≃ₗᵢ[ℂ] H := U.symm
  have hex : ∃ φ : V.conjVonNeumannAlgebra (⊤ : VonNeumannAlgebra H₀) → ℝ≥0∞,
      (V.conjVonNeumannAlgebra (⊤ : VonNeumannAlgebra H₀)).IsSubadditiveWeight φ ∧
      (V.conjVonNeumannAlgebra (⊤ : VonNeumannAlgebra H₀)).PreservesDirectedSuprema φ ∧
      ¬ (V.conjVonNeumannAlgebra (⊤ : VonNeumannAlgebra H₀)).IsSigmaWeaklyLowerSemicontinuous φ :=
    ⟨V.conjWeight ⊤ choiJoWeight,
      VonNeumannAlgebra.isSubadditiveWeight_conjWeight V ⊤ isSubadditiveWeight_choiJoWeight,
      VonNeumannAlgebra.preservesDirectedSuprema_conjWeight V ⊤
        preservesDirectedSuprema_choiJoWeight,
      mt (VonNeumannAlgebra.isSigmaWeaklyLowerSemicontinuous_conjWeight_iff V ⊤).mp
        not_isSigmaWeaklyLowerSemicontinuous_choiJoWeight⟩
  rwa [V.conjVonNeumannAlgebra_top] at hex

end Papers.arxiv_2608_23896
