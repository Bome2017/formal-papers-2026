module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21325.GaussianIntegrability

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Integration by Parts and Spherical Orthogonality of Deformed Harmonics

Formalizes Dunkl integration by parts and `\pi^2` symmetry with the Gaussian Calogero--Jastrow
measure for `2 ≤ N`, `0 ≤ g`, and proves unit-sphere orthogonality of deformed spherical
harmonics `h_m` and `h^{\mathrm{sym}}_k` for distinct orbital quantum numbers (`\eqref{phihn}`,
`\eqref{phihns}`, `dynCoul-archiv-final.tex:1037, 1256`).

## Main declarations

- `integral_gaussJastrowPoly_dunklOp_skew`: Skew-Hermiticity of `∇_i` on Gaussian--Jastrow
  polynomial products `e^{-‖x‖^2/2} \phi(x) P(x)` for `2 ≤ N`, `0 ≤ g`.
- `integral_gaussJastrowPoly_momSqOp_symm`: Symmetry of `\pi^2` on Gaussian--Jastrow
  polynomial products.
- `integral_toSphere_angHarmFun_eq_zero_of_ne`, `integral_toSphere_symAngHarmFun_eq_zero_of_ne`:
  Unit-sphere orthogonality of `angHarmFun` and `symAngHarmFun` for distinct orbital degrees.

## Source correspondence

- `dynCoul-archiv-final.tex` (`arXiv:2603.21325v2`), Sections 5.1--5.2
  (`1024--1048`, `1142--1155`, `1256`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2603_21325
public section

open scoped ContDiff RealInnerProductSpace Topology
open MeasureTheory

/-! ### Real-Line FTC Lemma Avoiding a Finite Singular Set -/

private lemma list_pairwise_lt_of_nodup_le {L : List ℝ} (hnd : L.Nodup)
    (hle : L.Pairwise (· ≤ ·)) : L.Pairwise (· < ·) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd; rw [List.pairwise_cons] at hle ⊢
    exact ⟨fun y hy ↦ lt_of_le_of_ne (hle.1 y hy) fun he ↦ hnd.1 (he ▸ hy), ih hnd.2 hle.2⟩

private lemma integral_eq_zero_of_hasDerivAt_finset {F F' : ℝ → ℂ} (s : Finset ℝ)
    (hcont : Continuous F) (hderiv : ∀ t ∉ s, HasDerivAt F (F' t) t) (hF' : Integrable F')
    (hbot : Filter.Tendsto F Filter.atBot (𝓝 0)) (htop : Filter.Tendsto F Filter.atTop (𝓝 0))
    (hs : ∀ t ∈ s, F t = 0) : ∫ t : ℝ, F' t = 0 := by
  have hind : ∀ (L : List ℝ) (a : ℝ), L.Pairwise (· < ·) → (∀ p ∈ L, a < p) →
      (∀ p ∈ L, F p = 0) → (∀ t ∈ Set.Ioi a, t ∉ L → HasDerivAt F (F' t) t) →
      IntegrableOn F' (Set.Ioi a) → F a = 0 → ∫ t in Set.Ioi a, F' t = 0 := by
    intro L
    induction L with
    | nil =>
      intro a _ _ _ hda hint ha
      rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt
        (fun t ht ↦ hda t ht (by simp)) hint htop, ha, sub_zero]
    | cons b L ih =>
      intro a hpw hgt hzero hda hint ha
      rw [List.pairwise_cons] at hpw
      have hab : a < b := hgt b (by simp)
      have hb0 : F b = 0 := hzero b (by simp)
      have hun : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab.le).symm
      rw [hun, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hab.le))]
      have h1 : ∫ t in Set.Ioc a b, F' t = 0 := by
        rw [← intervalIntegral.integral_of_le hab.le]
        have hii : IntervalIntegrable F' volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
            (hint.mono_set Set.Ioc_subset_Ioi_self)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont.continuousOn
          (fun t ht ↦ hda t ht.1 fun hm ↦ by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ht.2.ne rfl
            · exact absurd (hpw.1 t hm') (not_lt.mpr ht.2.le)) hii, hb0, ha, sub_zero]
      have h2 : ∫ t in Set.Ioi b, F' t = 0 :=
        ih b hpw.2 (fun p hp ↦ hpw.1 p hp) (fun p hp ↦ hzero p (by simp [hp]))
          (fun t ht hnot ↦ hda t (hab.trans ht) fun hm ↦ by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ht.ne' rfl
            · exact hnot hm') (hint.mono_set (Set.Ioi_subset_Ioi hab.le)) hb0
      rw [h1, h2, add_zero]
  by_cases hne : s.Nonempty
  · let L := s.sort (· ≤ ·)
    have hL_ne : L ≠ [] := by
      intro he; rcases hne with ⟨x, hx⟩
      have hxL : x ∈ L := (s.mem_sort (· ≤ ·)).mpr hx
      simp [he] at hxL
    obtain ⟨p₀, rest, hL_eq⟩ := List.exists_cons_of_ne_nil hL_ne
    have hpw : L.Pairwise (· < ·) :=
      list_pairwise_lt_of_nodup_le (s.sort_nodup (· ≤ ·)) (s.pairwise_sort (· ≤ ·))
    rw [hL_eq, List.pairwise_cons] at hpw
    have hp₀s : p₀ ∈ s := (s.mem_sort (· ≤ ·)).mp (by change p₀ ∈ L; rw [hL_eq]; simp)
    have hp₀_zero : F p₀ = 0 := hs p₀ hp₀s
    have hIic : ∫ t in Set.Iic p₀, F' t = 0 := by
      have hda_ic : ∀ t ∈ Set.Iio p₀, HasDerivAt F (F' t) t := fun t ht ↦ by
        refine hderiv t fun hts ↦ ?_
        have htL : t ∈ p₀ :: rest := by rw [← hL_eq]; exact (s.mem_sort (· ≤ ·)).mpr hts
        rcases List.mem_cons.mp htL with rfl | htr
        · exact ht.ne rfl
        · exact absurd (hpw.1 t htr) (not_lt.mpr ht.le)
      rw [integral_Iic_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hda_ic hF'.integrableOn
        hbot, hp₀_zero, sub_zero]
    have hIoi : ∫ t in Set.Ioi p₀, F' t = 0 := by
      refine hind rest p₀ hpw.2 (fun p hp ↦ hpw.1 p hp) (fun p hp ↦ hs p ?_)
        (fun t ht hnot ↦ hderiv t fun hts ↦ ?_) hF'.integrableOn hp₀_zero
      · exact (s.mem_sort (· ≤ ·)).mp
          (by change p ∈ L; rw [hL_eq]; exact List.mem_cons_of_mem p₀ hp)
      · have htL : t ∈ p₀ :: rest := by rw [← hL_eq]; exact (s.mem_sort (· ≤ ·)).mpr hts
        rcases List.mem_cons.mp htL with rfl | htr
        · exact ht.ne' rfl
        · exact hnot htr
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := p₀),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hF'.integrableOn hF'.integrableOn, hIic, hIoi, add_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [integral_of_hasDerivAt_of_tendsto (fun t ↦ hderiv t (by simp [hne])) hF' hbot htop,
      sub_zero]

/-! ### Global Smooth/Continuous Representative and Gaussian Integration by Parts -/

private noncomputable def rawJastrowProd (N : ℕ) (g : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), |x i - x j| ^ g

private noncomputable def rawΨ (N : ℕ) (g : ℝ) (P : MvPolynomial (Fin N) ℂ)
    (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ((Real.exp (-‖x‖ ^ 2 / 2) * rawJastrowProd N g x : ℝ) : ℂ) *
    MvPolynomial.eval (fun k ↦ (x k : ℂ)) P

private lemma continuous_mvPolyEval {N : ℕ} (P : MvPolynomial (Fin N) ℂ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ MvPolynomial.eval (fun k ↦ (x k : ℂ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p q hp hq =>
    have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦
        MvPolynomial.eval (fun k ↦ (x k : ℂ)) (p + q)) =
        (fun x ↦ MvPolynomial.eval (fun k ↦ (x k : ℂ)) p) +
          fun x ↦ MvPolynomial.eval (fun k ↦ (x k : ℂ)) q := funext fun x ↦ map_add _ _ _
    rw [heq]; exact hp.add hq
  | mul_X p k hp =>
    have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦
        MvPolynomial.eval (fun j ↦ (x j : ℂ)) (p * MvPolynomial.X k)) =
        (fun x ↦ MvPolynomial.eval (fun j ↦ (x j : ℂ)) p) *
          fun x ↦ (x k : ℂ) := funext fun x ↦ by simp
    rw [heq]
    exact hp.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) k))

private lemma continuous_prod_finset {ι α R : Type*} [TopologicalSpace α] [CommMonoid R]
    [TopologicalSpace R] [ContinuousMul R] (s : Finset ι) {f : ι → α → R}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s his ih =>
    have heq : (fun x ↦ ∏ j ∈ insert i s, f j x) = f i * fun x ↦ ∏ j ∈ s, f j x :=
      funext fun x ↦ Finset.prod_insert his
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_rawΨ {N : ℕ} {g : ℝ} (hg : 0 ≤ g) (P : MvPolynomial (Fin N) ℂ) :
    Continuous (rawΨ N g P) := by
  have hexp : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-‖x‖ ^ 2 / 2)) :=
    Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 2)
  have hjast : Continuous (rawJastrowProd N g) := by
    unfold rawJastrowProd
    exact continuous_prod_finset Finset.univ fun a _ ↦
      continuous_prod_finset (Finset.univ.filter (fun j : Fin N ↦ a < j)) fun b _ ↦
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) a).sub
          (PiLp.continuous_apply 2 (fun _ ↦ ℝ) b)).abs.rpow_const fun _ ↦ Or.inr hg
  exact (Complex.continuous_ofReal.comp (hexp.mul hjast)).mul (continuous_mvPolyEval P)

private lemma rawΨ_eq_gaussJastrowPoly {N : ℕ} (g : ℝ) (P : MvPolynomial (Fin N) ℂ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    rawΨ N g P x = (gaussJastrowPoly N g P).extend x := by
  rw [rawΨ, gaussJastrowPoly_def, RegFun.extend_mul, RegFun.extend_mul, gaussFun_apply_of_mem hx,
    calogeroJastrowFun_apply_of_mem g hx, mvPolyRegFun_apply_of_mem P hx,
    Complex.ofReal_mul, mul_assoc]
  rfl

private lemma rawJastrowProd_le {N : ℕ} {g : ℝ} (hg : 0 ≤ g) (x : EuclideanSpace ℝ (Fin N)) :
    rawJastrowProd N g x ≤ 2 ^ (N * N * Nat.ceil g) * (1 + ‖x‖) ^ (N * N * Nat.ceil g) := by
  let M := Nat.ceil g
  have hbd (i j : Fin N) : |x i - x j| ^ g ≤ (2 * (1 + ‖x‖)) ^ M := by
    have hdiff : |x i - x j| ≤ 2 * (1 + ‖x‖) := by
      have hi : |x i| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x i)
      have hj : |x j| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x j)
      have : |x i - x j| ≤ |x i| + |x j| := abs_sub _ _
      linarith
    exact (Real.rpow_le_rpow (abs_nonneg _) hdiff hg).trans
      ((Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg x]) (Nat.le_ceil g)).trans_eq
        (Real.rpow_natCast _ _))
  have hbase : 1 ≤ 2 * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
  have hprod : rawJastrowProd N g x ≤
      ∏ _i : Fin N, ∏ _j ∈ (Finset.univ : Finset (Fin N)), (2 * (1 + ‖x‖)) ^ M := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      fun i _ ↦ ?_
    calc ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), |x i - x j| ^ g
        ≤ ∏ _j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (2 * (1 + ‖x‖)) ^ M :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hbd i j
      _ ≤ ∏ _j ∈ (Finset.univ : Finset (Fin N)), (2 * (1 + ‖x‖)) ^ M :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
            (fun _ _ ↦ by positivity) fun _ _ _ ↦ one_le_pow₀ hbase
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_pow,
    show M * N * N = N * N * Nat.ceil g by dsimp [M]; ring] using hprod

private lemma tendsto_abs_pow_mul_exp_neg_sq {D : ℕ} {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    {F : ℝ → ℂ} (hbd : ∀ t : ℝ, ‖F t‖ ≤ K * (C + |t|) ^ D * Real.exp (-t ^ 2)) :
    Filter.Tendsto F Filter.atBot (𝓝 0) ∧ Filter.Tendsto F Filter.atTop (𝓝 0) := by
  let M : ℝ := K * (1 + C) ^ D
  have hM : 0 ≤ M := by positivity
  have h_abs_top : Filter.Tendsto (fun t : ℝ ↦ |t|) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun (b : ℝ) ↦ ⟨b, fun (a : ℝ) ha ↦ ha.trans (le_abs_self a)⟩
  have h_abs_bot : Filter.Tendsto (fun t : ℝ ↦ |t|) Filter.atBot Filter.atTop :=
    Filter.tendsto_atBot_atTop.mpr fun (b : ℝ) ↦
      ⟨-b, fun (a : ℝ) ha ↦ by linarith [neg_le_abs a]⟩
  have hlim : Filter.Tendsto (fun t : ℝ ↦ M * (|t| ^ (D : ℝ) * Real.exp (-1 * |t|)))
      Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t : ℝ ↦ M * (|t| ^ (D : ℝ) * Real.exp (-1 * |t|)))
        Filter.atBot (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D : ℝ) 1 zero_lt_one).const_mul M
    simp only [mul_zero] at h0
    exact ⟨h0.comp h_abs_top, h0.comp h_abs_bot⟩
  have hle : ∀ t : ℝ, 1 ≤ |t| → ‖F t‖ ≤ M * (|t| ^ (D : ℝ) * Real.exp (-1 * |t|)) := fun t ht ↦ by
    have h1 : (C + |t|) ^ D ≤ ((1 + C) * |t|) ^ D :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) D
    have hexp : Real.exp (-t ^ 2) ≤ Real.exp (-1 * |t|) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_abs t])
    calc ‖F t‖ ≤ K * (C + |t|) ^ D * Real.exp (-t ^ 2) := hbd t
      _ ≤ K * ((1 + C) * |t|) ^ D * Real.exp (-1 * |t|) := by gcongr
      _ = M * (|t| ^ (D : ℝ) * Real.exp (-1 * |t|)) := by
          dsimp [M]; rw [mul_pow, Real.rpow_natCast]; ring
  have hbot : Filter.Tendsto F Filter.atBot (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim.2 (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with t ht
    exact hle t (by rw [abs_of_nonpos (by linarith)]; linarith)
  have htop : Filter.Tendsto F Filter.atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim.1 (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    exact hle t (by rw [abs_of_nonneg (by linarith)]; linarith)
  exact ⟨hbot, htop⟩

private lemma integral_gaussJastrowPoly_pderivOp_skew {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    (i : Fin N) (P Q : MvPolynomial (Fin N) ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        star ((gaussJastrowPoly N g P).extend x) *
          (pderivOp i (gaussJastrowPoly N g Q)).extend x =
      -∫ x : EuclideanSpace ℝ (Fin N),
        star ((pderivOp i (gaussJastrowPoly N g P)).extend x) *
          (gaussJastrowPoly N g Q).extend x := by
  let I : EuclideanSpace ℝ (Fin N) → ℂ := fun x ↦
    star ((pderivOp i (gaussJastrowPoly N g P)).extend x) * (gaussJastrowPoly N g Q).extend x +
      star ((gaussJastrowPoly N g P).extend x) * (pderivOp i (gaussJastrowPoly N g Q)).extend x
  have hI_l : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      star ((pderivOp i (gaussJastrowPoly N g P)).extend x) *
        (gaussJastrowPoly N g Q).extend x) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (integrable_pderiv_gaussJastrowPoly hN hg i Q P)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp; ring)
  have hI_r : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      star ((gaussJastrowPoly N g P).extend x) *
        (pderivOp i (gaussJastrowPoly N g Q)).extend x) :=
    integrable_pderiv_gaussJastrowPoly hN hg i P Q
  have hI_int : Integrable I := hI_l.add hI_r
  suffices hzero : ∫ x : EuclideanSpace ℝ (Fin N), I x = 0 by
    have hsum := integral_add hI_l hI_r
    change ∫ x, I x = _ at hsum
    rw [hzero] at hsum
    exact eq_neg_of_add_eq_zero_right hsum.symm
  obtain ⟨n, hnN⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
  subst hnN
  have hn : 1 ≤ n := by omega
  let Φ : (ℝ × (Fin n → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
  have hmp : MeasurePreserving Φ volume volume :=
    (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  have hI_prod : Integrable (fun z : ℝ × (Fin n → ℝ) ↦ I (Φ z)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hmp.integrable_comp_of_integrable hI_int
  rw [← hmp.integral_comp Φ.measurableEmbedding I, Measure.volume_eq_prod,
    integral_prod_symm _ hI_prod]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hI_prod.prod_left_ae] with y hy_int
  by_cases hy_eq : ∃ k₁ k₂ : Fin n, k₁ ≠ k₂ ∧ y k₁ = y k₂
  · rcases hy_eq with ⟨k₁, k₂, hk12, hyeq⟩
    have hnot (t : ℝ) : Φ (t, y) ∉ regDomain (n + 1) := fun hmem ↦ by
      have hk : i.succAbove k₁ ≠ i.succAbove k₂ := i.succAbove_right_injective.ne hk12
      have hv1 : (Φ (t, y)).ofLp (i.succAbove k₁) = y k₁ := by
        simp [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv]
      have hv2 : (Φ (t, y)).ofLp (i.succAbove k₂) = y k₂ := by
        simp [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv]
      exact (mem_regDomain_iff.mp hmem).2 _ _ hk (by rw [hv1, hv2, hyeq])
    have hI0 : ∀ t : ℝ, I (Φ (t, y)) = 0 := fun t ↦ by
      dsimp [I]
      rw [(gaussJastrowPoly (n + 1) g P).extend_apply_of_notMem (hnot t),
        (gaussJastrowPoly (n + 1) g Q).extend_apply_of_notMem (hnot t)]
      simp
    simp_rw [hI0]
    exact integral_zero _ _
  · push Not at hy_eq
    let s : Finset ℝ := Finset.univ.image y
    have hmem_of_notMem : ∀ t ∉ s, Φ (t, y) ∈ regDomain (n + 1) := fun t hts ↦ by
      have hty : ∀ k : Fin n, t ≠ y k := fun k htk ↦
        hts (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, htk.symm⟩)
      have hcoord_i : (Φ (t, y)).ofLp i = t := by
        simp [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv]
      have hcoord_s (k : Fin n) : (Φ (t, y)).ofLp (i.succAbove k) = y k := by
        simp [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv]
      rw [mem_regDomain_iff]; refine ⟨?_, fun a b hab ↦ ?_⟩
      · intro h0
        have k₀ : Fin n := ⟨0, hn⟩
        have ha : (Φ (t, y)).ofLp i = 0 := by simpa using congrArg (fun v ↦ v.ofLp i) h0
        have hb : (Φ (t, y)).ofLp (i.succAbove k₀) = 0 := by
          simpa using congrArg (fun v ↦ v.ofLp (i.succAbove k₀)) h0
        rw [hcoord_i] at ha; rw [hcoord_s k₀] at hb
        exact hty k₀ (ha.trans hb.symm)
      · rcases eq_or_ne a i with rfl | hne_a
        · obtain ⟨kb, rfl⟩ := Fin.exists_succAbove_eq hab.symm
          rw [hcoord_i, hcoord_s kb]; exact hty kb
        · obtain ⟨ka, rfl⟩ := Fin.exists_succAbove_eq hne_a
          rcases eq_or_ne b i with rfl | hne_b
          · rw [hcoord_s ka, hcoord_i]; exact (hty ka).symm
          · obtain ⟨kb, rfl⟩ := Fin.exists_succAbove_eq hne_b
            rw [hcoord_s ka, hcoord_s kb]
            exact hy_eq ka kb fun heq ↦ hab (by rw [heq])
    have hΦ_line (t : ℝ) : Φ (t, y) = Φ (0, y) + t • basisVec i := by
      ext k
      simp only [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
        MeasurableEquiv.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        basisVec_apply, PiLp.toLp_apply]
      exact i.succAboveCases (by simp) (fun j ↦ by simp [Fin.succAbove_ne]) k
    have hΦ_deriv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Φ (s, y)) (basisVec i) t := by
      have hd : HasDerivAt (fun s : ℝ ↦ Φ (0, y) + s • basisVec i) (basisVec i) t := by
        simpa using ((hasDerivAt_id t).smul_const (basisVec i)).const_add (Φ (0, y))
      exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hΦ_line)
    have hΦ_cont : Continuous (fun t : ℝ ↦ Φ (t, y)) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hΦ_deriv t).continuousAt
    let F : ℝ → ℂ := fun t ↦ star (rawΨ (n + 1) g P (Φ (t, y))) * rawΨ (n + 1) g Q (Φ (t, y))
    have hF_cont : Continuous F :=
      (continuous_star.comp ((continuous_rawΨ hg P).comp hΦ_cont)).mul
        ((continuous_rawΨ hg Q).comp hΦ_cont)
    have hF_deriv : ∀ t ∉ s, HasDerivAt F (I (Φ (t, y))) t := fun t hts ↦ by
      have hm : Φ (t, y) ∈ regDomain (n + 1) := hmem_of_notMem t hts
      have hev : ∀ᶠ u in 𝓝 t, Φ (u, y) ∈ regDomain (n + 1) :=
        ((hΦ_deriv t).continuousAt.preimage_mem_nhds ((isOpen_regDomain (n + 1)).mem_nhds hm))
      have hd_reg (R : MvPolynomial (Fin (n + 1)) ℂ) :
          HasDerivAt (fun u : ℝ ↦ rawΨ (n + 1) g R (Φ (u, y)))
            ((pderivOp i (gaussJastrowPoly (n + 1) g R)).extend (Φ (t, y))) t := by
        have h1 := ((gaussJastrowPoly (n + 1) g R).hasFDerivAt hm).comp_hasDerivAt t (hΦ_deriv t)
        rw [← pderivOp_apply_of_mem i _ hm] at h1
        exact h1.congr_of_eventuallyEq (hev.mono fun u hu ↦ rawΨ_eq_gaussJastrowPoly g R hu)
      have hP_star : HasDerivAt (fun u : ℝ ↦ star (rawΨ (n + 1) g P (Φ (u, y))))
          (star ((pderivOp i (gaussJastrowPoly (n + 1) g P)).extend (Φ (t, y)))) t :=
        (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hd_reg P)).congr_deriv (by simp)
      refine (hP_star.mul (hd_reg Q)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      simp [I, rawΨ_eq_gaussJastrowPoly g P hm, rawΨ_eq_gaussJastrowPoly g Q hm]
    obtain ⟨Cp, dp, hCp0, hCp⟩ := mvPoly_norm_bound P
    obtain ⟨Cq, dq, hCq0, hCq⟩ := mvPoly_norm_bound Q
    let M : ℕ := 2 * ((n + 1) * (n + 1) * Nat.ceil g)
    let K : ℝ := 2 ^ M * Cp * Cq * (1 + ‖Φ (0, y)‖) ^ (M + dp + dq) * 2 ^ (M + dp + dq)
    have hF_bd : ∀ t : ℝ, ‖F t‖ ≤ K * ((1 + ‖Φ (0, y)‖) + |t|) ^ (M + dp + dq) *
        Real.exp (-t ^ 2) := fun t ↦ by
      have hnorm_ge : t ^ 2 ≤ ‖Φ (t, y)‖ ^ 2 := by
        have h1 : |t| ≤ ‖Φ (t, y)‖ := by
          have hi : (Φ (t, y)).ofLp i = t := by
            simp [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
              Fin.insertNthEquiv]
          simpa [hi] using (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (Φ (t, y)) i)
        simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h1)
      have hnorm_le : 1 + ‖Φ (t, y)‖ ≤ (1 + ‖Φ (0, y)‖) + |t| := by
        have hb : ‖basisVec (N := n + 1) i‖ = 1 := by
          rw [basisVec_def, PiLp.norm_single, norm_one]
        have htri : ‖Φ (t, y)‖ ≤ ‖Φ (0, y)‖ + |t| := by
          rw [hΦ_line t]
          calc ‖Φ (0, y) + t • basisVec i‖ ≤ ‖Φ (0, y)‖ + ‖t • basisVec i‖ := norm_add_le _ _
            _ = ‖Φ (0, y)‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, hb, mul_one]
        linarith
      have hexp_le : Real.exp (-‖Φ (t, y)‖ ^ 2 / 2) * Real.exp (-‖Φ (t, y)‖ ^ 2 / 2) ≤
          Real.exp (-t ^ 2) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; linarith
      have hraw (R : MvPolynomial (Fin (n + 1)) ℂ) {CR : ℝ} {dR : ℕ} (_hCR0 : 0 ≤ CR)
          (hCR : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
            ‖MvPolynomial.eval (fun k ↦ (x k : ℂ)) R‖ ≤ CR * (1 + ‖x‖) ^ dR) :
          ‖rawΨ (n + 1) g R (Φ (t, y))‖ ≤ 2 ^ ((n + 1) * (n + 1) * Nat.ceil g) * CR *
            ((1 + ‖Φ (0, y)‖) + |t|) ^ ((n + 1) * (n + 1) * Nat.ceil g + dR) *
            Real.exp (-‖Φ (t, y)‖ ^ 2 / 2) := by
        have h1n : (1 + ‖Φ (t, y)‖) ^ ((n + 1) * (n + 1) * Nat.ceil g) ≤
            ((1 + ‖Φ (0, y)‖) + |t|) ^ ((n + 1) * (n + 1) * Nat.ceil g) :=
          pow_le_pow_left₀ (by positivity) hnorm_le _
        have h1d : (1 + ‖Φ (t, y)‖) ^ dR ≤ ((1 + ‖Φ (0, y)‖) + |t|) ^ dR :=
          pow_le_pow_left₀ (by positivity) hnorm_le _
        have hj_nn : 0 ≤ rawJastrowProd (n + 1) g (Φ (t, y)) := by
          unfold rawJastrowProd
          exact Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
        rw [rawΨ, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hj_nn)]
        calc Real.exp (-‖Φ (t, y)‖ ^ 2 / 2) * rawJastrowProd (n + 1) g (Φ (t, y)) *
              ‖MvPolynomial.eval _ R‖
            ≤ Real.exp (-‖Φ (t, y)‖ ^ 2 / 2) *
                (2 ^ ((n + 1) * (n + 1) * Nat.ceil g) *
                  (1 + ‖Φ (t, y)‖) ^ ((n + 1) * (n + 1) * Nat.ceil g)) *
                (CR * (1 + ‖Φ (t, y)‖) ^ dR) := by
              gcongr
              · exact rawJastrowProd_le hg (Φ (t, y))
              · exact hCR (Φ (t, y))
          _ ≤ Real.exp (-‖Φ (t, y)‖ ^ 2 / 2) *
                (2 ^ ((n + 1) * (n + 1) * Nat.ceil g) *
                  ((1 + ‖Φ (0, y)‖) + |t|) ^ ((n + 1) * (n + 1) * Nat.ceil g)) *
                (CR * ((1 + ‖Φ (0, y)‖) + |t|) ^ dR) := by gcongr
          _ = 2 ^ ((n + 1) * (n + 1) * Nat.ceil g) * CR *
                ((1 + ‖Φ (0, y)‖) + |t|) ^ ((n + 1) * (n + 1) * Nat.ceil g + dR) *
                Real.exp (-‖Φ (t, y)‖ ^ 2 / 2) := by
              rw [pow_add]; ring
      have hK_ge : 2 ^ M * Cp * Cq ≤ K := by
        dsimp [K]
        have h1 : 1 ≤ (1 + ‖Φ (0, y)‖) ^ (M + dp + dq) :=
          one_le_pow₀ (by linarith [norm_nonneg (Φ (0, y))])
        have h2 : (1 : ℝ) ≤ 2 ^ (M + dp + dq) := one_le_pow₀ (by norm_num)
        calc 2 ^ M * Cp * Cq
            = (2 ^ M * Cp * Cq) * 1 * 1 := by ring
          _ ≤ (2 ^ M * Cp * Cq) * (1 + ‖Φ (0, y)‖) ^ (M + dp + dq) * 2 ^ (M + dp + dq) := by
              gcongr
      calc ‖F t‖ = ‖rawΨ (n + 1) g P (Φ (t, y))‖ * ‖rawΨ (n + 1) g Q (Φ (t, y))‖ := by
            simp [F]
        _ ≤ (2 ^ ((n + 1) * (n + 1) * Nat.ceil g) * Cp *
              ((1 + ‖Φ (0, y)‖) + |t|) ^ ((n + 1) * (n + 1) * Nat.ceil g + dp) *
              Real.exp (-‖Φ (t, y)‖ ^ 2 / 2)) *
            (2 ^ ((n + 1) * (n + 1) * Nat.ceil g) * Cq *
              ((1 + ‖Φ (0, y)‖) + |t|) ^ ((n + 1) * (n + 1) * Nat.ceil g + dq) *
              Real.exp (-‖Φ (t, y)‖ ^ 2 / 2)) := by
            gcongr
            · exact hraw P hCp0 hCp
            · exact hraw Q hCq0 hCq
        _ = (2 ^ M * Cp * Cq) * ((1 + ‖Φ (0, y)‖) + |t|) ^ (M + dp + dq) *
              (Real.exp (-‖Φ (t, y)‖ ^ 2 / 2) * Real.exp (-‖Φ (t, y)‖ ^ 2 / 2)) := by
            dsimp [M]
            rw [show 2 * ((n + 1) * (n + 1) * Nat.ceil g) =
              (n + 1) * (n + 1) * Nat.ceil g + (n + 1) * (n + 1) * Nat.ceil g by ring,
              pow_add, pow_add, pow_add, pow_add]; ring
        _ ≤ K * ((1 + ‖Φ (0, y)‖) + |t|) ^ (M + dp + dq) * Real.exp (-t ^ 2) := by
            gcongr
    obtain ⟨hbot, htop⟩ := tendsto_abs_pow_mul_exp_neg_sq (by positivity) (by positivity) hF_bd
    by_cases hg0 : g = 0
    · subst hg0
      have hF_diff : ∀ t : ℝ, DifferentiableAt ℝ F t := fun t ↦ by
        have hr0 (R : MvPolynomial (Fin (n + 1)) ℂ) :
            (fun u : ℝ ↦ rawΨ (n + 1) 0 R (Φ (u, y))) =
              fun u : ℝ ↦ ((Real.exp (-‖Φ (u, y)‖ ^ 2 / 2) : ℝ) : ℂ) *
                MvPolynomial.eval (fun k ↦ ((Φ (u, y)) k : ℂ)) R := funext fun u ↦ by
          simp [rawΨ, rawJastrowProd]
        have hd_raw (R : MvPolynomial (Fin (n + 1)) ℂ) :
            Differentiable ℝ (fun u : ℝ ↦ rawΨ (n + 1) 0 R (Φ (u, y))) := by
          rw [hr0]
          have hnorm_sq : Differentiable ℝ (fun u : ℝ ↦ ‖Φ (u, y)‖ ^ 2) := by
            have heq : (fun u : ℝ ↦ ‖Φ (u, y)‖ ^ 2) = fun u : ℝ ↦
                u ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 := funext fun u ↦ by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
                Fin.sum_univ_succAbove (fun k ↦ ‖(Φ (u, y)).ofLp k‖ ^ 2) i]
              have hi : (Φ (u, y)).ofLp i = u := by
                simp [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
                  Fin.insertNthEquiv]
              rw [hi, Real.norm_eq_abs, sq_abs]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hk : (Φ (u, y)).ofLp (i.succAbove k) = y k := by
                simp [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
                  Fin.insertNthEquiv]
              rw [hk]
            rw [heq]; exact (differentiable_id.pow 2).add_const _
          have hexp : Differentiable ℝ (fun u : ℝ ↦ (Real.exp (-‖Φ (u, y)‖ ^ 2 / 2) : ℂ)) :=
            Complex.ofRealCLM.differentiable.comp
              (Real.differentiable_exp.comp (hnorm_sq.neg.div_const 2))
          have heval : Differentiable ℝ (fun u : ℝ ↦
              MvPolynomial.eval (fun k ↦ ((Φ (u, y)) k : ℂ)) R) := by
            induction R using MvPolynomial.induction_on with
            | C c => simp
            | add p q hp hq =>
              have heq : (fun u : ℝ ↦
                  MvPolynomial.eval (fun k ↦ ((Φ (u, y)) k : ℂ)) (p + q)) =
                  (fun u ↦ MvPolynomial.eval (fun k ↦ ((Φ (u, y)) k : ℂ)) p) +
                    fun u ↦ MvPolynomial.eval (fun k ↦ ((Φ (u, y)) k : ℂ)) q :=
                funext fun u ↦ map_add _ _ _
              rw [heq]; exact hp.add hq
            | mul_X p k hp =>
              have heq : (fun u : ℝ ↦
                  MvPolynomial.eval (fun j ↦ ((Φ (u, y)) j : ℂ)) (p * MvPolynomial.X k)) =
                  (fun u ↦ MvPolynomial.eval (fun j ↦ ((Φ (u, y)) j : ℂ)) p) *
                    fun u ↦ ((Φ (u, y)) k : ℂ) := funext fun u ↦ by simp
              rw [heq]
              exact hp.mul (Complex.ofRealCLM.differentiable.comp
                (((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
                  ℝ).differentiable).comp fun u ↦ (hΦ_deriv u).differentiableAt))
          exact hexp.mul heval
        exact (Complex.conjCLE.differentiable.comp (hd_raw P) t).mul (hd_raw Q t)
      have hae : (fun t : ℝ ↦ I (Φ (t, y))) =ᵐ[volume] deriv F := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun t ht ↦ ?_) (s.finite_toSet.measure_zero volume)
        change ¬I (Φ (t, y)) = deriv F t at ht
        by_contra hnot
        exact ht ((hF_deriv t hnot).deriv).symm
      rw [integral_congr_ae hae]
      exact integral_of_hasDerivAt_of_tendsto (fun t ↦ (hF_diff t).hasDerivAt)
        (hy_int.congr hae) hbot htop |>.trans (sub_zero _)
    · have hgpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
      refine integral_eq_zero_of_hasDerivAt_finset s hF_cont hF_deriv hy_int hbot htop
        fun t hts ↦ ?_
      rcases Finset.mem_image.mp hts with ⟨k, _, rfl⟩
      have hj0 : rawJastrowProd (n + 1) g (Φ (y k, y)) = 0 := by
        let a : Fin (n + 1) := min i (i.succAbove k)
        let b : Fin (n + 1) := max i (i.succAbove k)
        have hne : i ≠ i.succAbove k := (i.succAbove_ne k).symm
        have hab : a < b := by
          rcases lt_or_gt_of_ne hne with h | h <;> simp [a, b, h, h.le]
        have hdiff0 : |(Φ (y k, y)) a - (Φ (y k, y)) b| = 0 := by
          have hi : (Φ (y k, y)).ofLp i = y k := by
            simp [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
              Fin.insertNthEquiv]
          have hk : (Φ (y k, y)).ofLp (i.succAbove k) = y k := by
            simp [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
              Fin.insertNthEquiv]
          rcases lt_or_gt_of_ne hne with h | h <;> simp [a, b, h.le, hi, hk]
        rw [rawJastrowProd]
        refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩) ?_
        rw [hdiff0, Real.zero_rpow hgpos.ne']
      simp [F, rawΨ, hj0]

private lemma integral_gaussJastrowPoly_invDiff_swap_skew {N : ℕ} (hN : 2 ≤ N) {g : ℝ}
    (_hg : 0 < g) {i j : Fin N} (hij : i ≠ j) (P Q : MvPolynomial (Fin N) ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        star ((gaussJastrowPoly N g P).extend x) *
          (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend x =
      -∫ x : EuclideanSpace ℝ (Fin N),
        star ((invDiffOp i j (swapOp i j (gaussJastrowPoly N g P))).extend x) *
          (gaussJastrowPoly N g Q).extend x := by
  have hmp : MeasurePreserving (⇑(swapVec (N := N) i j)) volume volume :=
    (swapVec i j).measurePreserving
  have hemb := (swapVec (N := N) i j).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  let f : EuclideanSpace ℝ (Fin N) → ℂ := fun x ↦
    star ((gaussJastrowPoly N g P).extend x) *
      (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend x
  rw [← hmp.integral_comp hemb f, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_regDomain (by omega)] with x hx
  have hxs : swapVec i j x ∈ regDomain N := mem_regDomain_swapVec hx i j
  dsimp only [f]
  have hxi : ((swapVec i j x).ofLp i : ℝ) = x j := (swapVec_apply i j x i).trans (by simp)
  have hxj : ((swapVec i j x).ofLp j : ℝ) = x i := (swapVec_apply i j x j).trans (by simp)
  rw [invDiffOp_apply_of_mem hij _ hxs, swapOp_apply, swapVec_swapVec, hxi, hxj,
    invDiffOp_apply_of_mem hij _ hx, swapOp_apply, star_mul, Complex.star_def, map_inv₀,
    Complex.conj_ofReal]
  have hne : ((x i - x j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ((mem_regDomain_iff.mp hx).2 i j hij))
  rw [show ((x j - x i : ℝ) : ℂ) = -((x i - x j : ℝ) : ℂ) by push_cast; ring, inv_neg]
  ring

private lemma integrable_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_insert his])

private lemma integral_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert his
    rw [heq, integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_sum_finset s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert his, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma regFun_sum_extend_aux {M : ℕ} (s : Finset (Fin M)) (F : Fin M → RegFun M)
    (x : EuclideanSpace ℝ (Fin M)) : (∑ j ∈ s, F j).extend x = ∑ j ∈ s, (F j).extend x :=
  map_sum (⟨⟨fun f : RegFun M ↦ f.extend x, RegFun.extend_zero x⟩,
    fun f g ↦ RegFun.extend_add f g x⟩ : RegFun M →+ ℂ) F s

theorem integral_gaussJastrowPoly_dunklOp_skew {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    (i : Fin N) (P Q : MvPolynomial (Fin N) ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        star ((gaussJastrowPoly N g P).extend x) *
          (dunklOp g i (gaussJastrowPoly N g Q)).extend x =
      -∫ x : EuclideanSpace ℝ (Fin N),
        star ((dunklOp g i (gaussJastrowPoly N g P)).extend x) *
          (gaussJastrowPoly N g Q).extend x := by
  by_cases hg0 : g = 0
  · subst hg0
    simpa [dunklOp_def] using integral_gaussJastrowPoly_pderivOp_skew hN le_rfl i P Q
  · have hgpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
    have hp := integral_gaussJastrowPoly_pderivOp_skew hN hg i P Q
    have hpd_l : Integrable (fun x ↦ star ((gaussJastrowPoly N g P).extend x) *
        (pderivOp i (gaussJastrowPoly N g Q)).extend x) :=
      integrable_pderiv_gaussJastrowPoly hN hg i P Q
    have hpd_r : Integrable (fun x ↦ star ((pderivOp i (gaussJastrowPoly N g P)).extend x) *
        (gaussJastrowPoly N g Q).extend x) :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (integrable_pderiv_gaussJastrowPoly hN hg i Q P)).congr
        (Filter.Eventually.of_forall fun x ↦ by simp; ring)
    have hsum_l_gen : ∀ s : Finset (Fin N), (∀ j ∈ s, j ≠ i) →
        Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
          ∑ j ∈ s, (g : ℂ) * (star ((gaussJastrowPoly N g P).extend x) *
            (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend x)) := by
      intro s hs
      exact integrable_sum_finset s _ fun j hj ↦
        (integrable_invDiff_swap_gaussJastrowPoly hN hgpos (hs j hj).symm P Q).const_mul (g : ℂ)
    have hsum_r_gen : ∀ s : Finset (Fin N), (∀ j ∈ s, j ≠ i) →
        Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
          ∑ j ∈ s, (g : ℂ) *
            (star ((invDiffOp i j (swapOp i j (gaussJastrowPoly N g P))).extend x) *
              (gaussJastrowPoly N g Q).extend x)) := by
      intro s hs
      exact integrable_sum_finset s _ fun j hj ↦
        ((Complex.conjCLE.toContinuousLinearMap.integrable_comp
          (integrable_invDiff_swap_gaussJastrowPoly hN hgpos (hs j hj).symm Q P)).congr
          (Filter.Eventually.of_forall fun x ↦ by simp; ring)).const_mul (g : ℂ)
    have hsl := hsum_l_gen (Finset.univ.erase i) fun j hj ↦ (Finset.mem_erase.mp hj).1
    have hsr := hsum_r_gen (Finset.univ.erase i) fun j hj ↦ (Finset.mem_erase.mp hj).1
    have hf_l : (fun x ↦ star ((gaussJastrowPoly N g P).extend x) *
        (dunklOp g i (gaussJastrowPoly N g Q)).extend x) =
        fun x ↦ star ((gaussJastrowPoly N g P).extend x) *
            (pderivOp i (gaussJastrowPoly N g Q)).extend x -
          ∑ j ∈ Finset.univ.erase i, (g : ℂ) * (star ((gaussJastrowPoly N g P).extend x) *
            (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend x) := funext fun x ↦ by
      rw [dunklOp_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        RegFun.extend_sub, RegFun.extend_smul, regFun_sum_extend_aux, mul_sub, Finset.mul_sum,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_apply_eq_comp]; ring
    have hf_r : (fun x ↦ star ((dunklOp g i (gaussJastrowPoly N g P)).extend x) *
        (gaussJastrowPoly N g Q).extend x) =
        fun x ↦ star ((pderivOp i (gaussJastrowPoly N g P)).extend x) *
            (gaussJastrowPoly N g Q).extend x -
          ∑ j ∈ Finset.univ.erase i, (g : ℂ) *
            (star ((invDiffOp i j (swapOp i j (gaussJastrowPoly N g P))).extend x) *
              (gaussJastrowPoly N g Q).extend x) := funext fun x ↦ by
      rw [dunklOp_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        RegFun.extend_sub, RegFun.extend_smul, regFun_sum_extend_aux, star_sub, star_mul,
        star_sum, Complex.star_def, Complex.conj_ofReal, sub_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_apply_eq_comp]; ring
    rw [hf_l, hf_r, integral_sub hpd_l hsl, integral_sub hpd_r hsr, hp]
    have hsum_eq : (∫ x, ∑ j ∈ Finset.univ.erase i, (g : ℂ) *
          (star ((gaussJastrowPoly N g P).extend x) *
            (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend x)) =
        -∫ x, ∑ j ∈ Finset.univ.erase i, (g : ℂ) *
          (star ((invDiffOp i j (swapOp i j (gaussJastrowPoly N g P))).extend x) *
            (gaussJastrowPoly N g Q).extend x) := by
      rw [integral_sum_finset _ _ fun j hj ↦ (integrable_invDiff_swap_gaussJastrowPoly hN hgpos
          (Finset.mem_erase.mp hj).1.symm P Q).const_mul (g : ℂ),
        integral_sum_finset _ _ fun j hj ↦ ((Complex.conjCLE.toContinuousLinearMap.integrable_comp
          (integrable_invDiff_swap_gaussJastrowPoly hN hgpos
            (Finset.mem_erase.mp hj).1.symm Q P)).congr
          (Filter.Eventually.of_forall fun x ↦ by simp; ring)).const_mul (g : ℂ),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_const_mul, integral_const_mul,
        integral_gaussJastrowPoly_invDiff_swap_skew hN hgpos (Finset.mem_erase.mp hj).1.symm P Q]
      ring
    rw [hsum_eq]; ring

theorem integral_gaussJastrowPoly_momSqOp_symm {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    (P Q : MvPolynomial (Fin N) ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        star ((momSqOp N g (gaussJastrowPoly N g P)).extend x) *
          (gaussJastrowPoly N g Q).extend x =
      ∫ x : EuclideanSpace ℝ (Fin N),
        star ((gaussJastrowPoly N g P).extend x) *
          (momSqOp N g (gaussJastrowPoly N g Q)).extend x := by
  have hterm (i : Fin N) :
      ∫ x : EuclideanSpace ℝ (Fin N),
          star ((dunklOp g i (dunklOp g i (gaussJastrowPoly N g P))).extend x) *
            (gaussJastrowPoly N g Q).extend x =
        ∫ x : EuclideanSpace ℝ (Fin N),
          star ((gaussJastrowPoly N g P).extend x) *
            (dunklOp g i (dunklOp g i (gaussJastrowPoly N g Q))).extend x := by
    have h1 := integral_gaussJastrowPoly_dunklOp_skew hN hg i
      (MvPolynomial.dunklOp N (g : ℂ) i P - MvPolynomial.X i * P) Q
    rw [← dunklOp_gaussJastrowPoly] at h1
    have h2 := integral_gaussJastrowPoly_dunklOp_skew hN hg i P
      (MvPolynomial.dunklOp N (g : ℂ) i Q - MvPolynomial.X i * Q)
    rw [← dunklOp_gaussJastrowPoly] at h2
    calc ∫ x, star ((dunklOp g i (dunklOp g i (gaussJastrowPoly N g P))).extend x) *
            (gaussJastrowPoly N g Q).extend x
        = -(-∫ x, star ((dunklOp g i (dunklOp g i (gaussJastrowPoly N g P))).extend x) *
            (gaussJastrowPoly N g Q).extend x) := (neg_neg _).symm
      _ = -∫ x, star ((dunklOp g i (gaussJastrowPoly N g P)).extend x) *
            (dunklOp g i (gaussJastrowPoly N g Q)).extend x := by rw [← h1]
      _ = ∫ x, star ((gaussJastrowPoly N g P).extend x) *
            (dunklOp g i (dunklOp g i (gaussJastrowPoly N g Q))).extend x := by rw [h2]
  have hf_l : (fun x ↦ star ((momSqOp N g (gaussJastrowPoly N g P)).extend x) *
      (gaussJastrowPoly N g Q).extend x) =
      fun x ↦ -∑ i : Fin N, star ((dunklOp g i (dunklOp g i (gaussJastrowPoly N g P))).extend x) *
        (gaussJastrowPoly N g Q).extend x := funext fun x ↦ by
    rw [momSqOp_eq_neg_sum_dunklOp_sq, LinearMap.neg_apply, LinearMap.sum_apply,
      RegFun.extend_neg, regFun_sum_extend_aux, star_neg, star_sum, neg_mul, Finset.sum_mul]
    congr 1
  have hf_r : (fun x ↦ star ((gaussJastrowPoly N g P).extend x) *
      (momSqOp N g (gaussJastrowPoly N g Q)).extend x) =
      fun x ↦ -∑ i : Fin N, star ((gaussJastrowPoly N g P).extend x) *
        (dunklOp g i (dunklOp g i (gaussJastrowPoly N g Q))).extend x := funext fun x ↦ by
    rw [momSqOp_eq_neg_sum_dunklOp_sq, LinearMap.neg_apply, LinearMap.sum_apply,
      RegFun.extend_neg, regFun_sum_extend_aux, mul_neg, Finset.mul_sum]
    congr 1
  let step2 (R : MvPolynomial (Fin N) ℂ) (i : Fin N) : MvPolynomial (Fin N) ℂ :=
    MvPolynomial.dunklOp N (g : ℂ) i (MvPolynomial.dunklOp N (g : ℂ) i R - MvPolynomial.X i * R) -
      MvPolynomial.X i * (MvPolynomial.dunklOp N (g : ℂ) i R - MvPolynomial.X i * R)
  have hstep2 (R : MvPolynomial (Fin N) ℂ) (i : Fin N) :
      dunklOp g i (dunklOp g i (gaussJastrowPoly N g R)) = gaussJastrowPoly N g (step2 R i) := by
    rw [dunklOp_gaussJastrowPoly, dunklOp_gaussJastrowPoly]
  have hint_l (i : Fin N) : Integrable (fun x ↦
      star ((dunklOp g i (dunklOp g i (gaussJastrowPoly N g P))).extend x) *
        (gaussJastrowPoly N g Q).extend x) := by
    rw [hstep2 P i]
    exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (integrable_norm_pow_mul_gaussJastrowPoly (by omega) hg Q (step2 P i) 0)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp; ring)
  have hint_r (i : Fin N) : Integrable (fun x ↦
      star ((gaussJastrowPoly N g P).extend x) *
        (dunklOp g i (dunklOp g i (gaussJastrowPoly N g Q))).extend x) := by
    rw [hstep2 Q i]
    exact (integrable_norm_pow_mul_gaussJastrowPoly (by omega) hg P (step2 Q i) 0).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  rw [hf_l, hf_r, integral_neg, integral_neg, integral_sum_finset _ _ fun i _ ↦ hint_l i,
    integral_sum_finset _ _ fun i _ ↦ hint_r i]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-! ### Unit-Sphere Orthogonality of Deformed Spherical Harmonics -/

private lemma integral_toSphere_harm_eq_zero_of_ne {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    {l₁ l₂ : ℕ} (hl : l₁ ≠ l₂) {H₁ H₂ A₁ A₂ : RegFun N}
    {P₁ P₂ : MvPolynomial (Fin N) ℂ}
    (hH₁ : H₁ = mvPolyRegFun N P₁) (hH₂ : H₂ = mvPolyRegFun N P₂)
    (hm₁ : momSqOp N g (calogeroJastrowFun N g * H₁) = 0)
    (hm₂ : momSqOp N g (calogeroJastrowFun N g * H₂) = 0)
    (he₁ : eulerOp N (calogeroJastrowFun N g * H₁) =
      ((calogeroCoupling N g + (l₁ : ℝ) : ℝ) : ℂ) • (calogeroJastrowFun N g * H₁))
    (he₂ : eulerOp N (calogeroJastrowFun N g * H₂) =
      ((calogeroCoupling N g + (l₂ : ℝ) : ℝ) : ℂ) • (calogeroJastrowFun N g * H₂))
    (hA₁ : calogeroJastrowFun N g * H₁ = radPowFun N (calogeroCoupling N g + (l₁ : ℝ)) * A₁)
    (hA₂ : calogeroJastrowFun N g * H₂ = radPowFun N (calogeroCoupling N g + (l₂ : ℝ)) * A₂)
    (hs₁ : ∀ {t : ℝ}, 0 < t → ∀ x, A₁.extend (t • x) = A₁.extend x)
    (hs₂ : ∀ {t : ℝ}, 0 < t → ∀ x, A₂.extend (t • x) = A₂.extend x) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      star (A₁.extend (u : EuclideanSpace ℝ (Fin N))) *
        A₂.extend (u : EuclideanSpace ℝ (Fin N)) ∂volume.toSphere = 0 := by
  have hmom_act (H : RegFun N) (l : ℕ)
      (hm : momSqOp N g (calogeroJastrowFun N g * H) = 0)
      (he : eulerOp N (calogeroJastrowFun N g * H) =
        ((calogeroCoupling N g + (l : ℝ) : ℝ) : ℂ) • (calogeroJastrowFun N g * H)) :
      ∀ x : EuclideanSpace ℝ (Fin N),
        (momSqOp N g (gaussFun N * (calogeroJastrowFun N g * H))).extend x =
          ((-‖x‖ ^ 2 + (2 * calogeroCoupling N g + (N : ℝ) + 2 * (l : ℝ)) : ℝ) : ℂ) *
            (gaussFun N * (calogeroJastrowFun N g * H)).extend x := by
    intro x
    by_cases hx : x ∈ regDomain N
    · have h0 := momSqOp_radFunOf_mul (N := N) g
        (fun r ↦ (Real.exp (-r ^ 2 / 2) : ℂ))
        (fun r ↦ ((-r * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ))
        (fun r ↦ (((r ^ 2 - 1) * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ))
        contDiffOn_gaussRaw contDiffOn_gaussDerivRaw contDiffOn_gaussSecondDerivRaw
        (fun r _ ↦ by
          have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
              (-r * Real.exp (-r ^ 2 / 2)) r := by
            simpa [mul_comm, div_eq_mul_inv] using ((hasDerivAt_pow 2 r).neg.div_const 2).exp
          simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hd)
        (fun r _ ↦ by
          have hd : HasDerivAt (fun t : ℝ ↦ -t * Real.exp (-t ^ 2 / 2))
              ((r ^ 2 - 1) * Real.exp (-r ^ 2 / 2)) r := by
            have hd1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) r := (hasDerivAt_id r).neg
            have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
                (-r * Real.exp (-r ^ 2 / 2)) r := by
              simpa [mul_comm, div_eq_mul_inv] using ((hasDerivAt_pow 2 r).neg.div_const 2).exp
            exact (hd1.mul hd2).congr_deriv (by ring)
          simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hd)
        (calogeroJastrowFun N g * H)
      rw [← gaussFun_def, hm, mul_zero, zero_sub, he, smul_smul, ← add_smul] at h0
      have hval := congrArg (fun f : RegFun N ↦ f.extend x) h0
      simp only [RegFun.extend_neg, RegFun.extend_add, RegFun.extend_mul, RegFun.extend_smul,
        radInvOp_apply_of_mem _ hx, radFunOf_apply_of_mem _ _ _ hx] at hval
      have hne : (‖x‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1).ne'
      rw [hval, RegFun.extend_mul, RegFun.extend_mul, gaussFun_apply_of_mem hx]
      simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_natCast,
        Complex.ofReal_one]
      field_simp [hne]; ring
    · rw [(momSqOp N g (gaussFun N * (calogeroJastrowFun N g * H))).extend_apply_of_notMem hx,
        (gaussFun N * (calogeroJastrowFun N g * H)).extend_apply_of_notMem hx, mul_zero]
  have h1 := hmom_act H₁ l₁ hm₁ he₁
  have h2 := hmom_act H₂ l₂ hm₂ he₂
  have hsym := integral_gaussJastrowPoly_momSqOp_symm hN hg P₁ P₂
  have hG₁ : gaussJastrowPoly N g P₁ = gaussFun N * (calogeroJastrowFun N g * H₁) := by
    rw [gaussJastrowPoly_def, hH₁]
  have hG₂ : gaussJastrowPoly N g P₂ = gaussFun N * (calogeroJastrowFun N g * H₂) := by
    rw [gaussJastrowPoly_def, hH₂]
  rw [hG₁, hG₂] at hsym
  have hint0 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      star ((gaussJastrowPoly N g P₁).extend x) * (gaussJastrowPoly N g P₂).extend x) :=
    (integrable_norm_pow_mul_gaussJastrowPoly (by omega) hg P₁ P₂ 0).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ((‖x‖ ^ 2 : ℝ) : ℂ) * star ((gaussJastrowPoly N g P₁).extend x) *
        (gaussJastrowPoly N g P₂).extend x) :=
    integrable_norm_pow_mul_gaussJastrowPoly (by omega) hg P₁ P₂ 2
  have hint2_neg : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      -(((‖x‖ ^ 2 : ℝ) : ℂ) * star ((gaussJastrowPoly N g P₁).extend x) *
        (gaussJastrowPoly N g P₂).extend x)) :=
    hint2.neg
  have hL : (∫ x, star ((momSqOp N g (gaussFun N * (calogeroJastrowFun N g * H₁))).extend x) *
        (gaussFun N * (calogeroJastrowFun N g * H₂)).extend x) =
      (-∫ x, ((‖x‖ ^ 2 : ℝ) : ℂ) * star ((gaussJastrowPoly N g P₁).extend x) *
          (gaussJastrowPoly N g P₂).extend x) +
        ((2 * calogeroCoupling N g + (N : ℝ) + 2 * (l₁ : ℝ) : ℝ) : ℂ) *
          (∫ x, star ((gaussJastrowPoly N g P₁).extend x) *
            (gaussJastrowPoly N g P₂).extend x) := by
    have heq : (fun x ↦ star ((momSqOp N g (gaussFun N *
            (calogeroJastrowFun N g * H₁))).extend x) *
          (gaussFun N * (calogeroJastrowFun N g * H₂)).extend x) =
        fun x ↦ -(((‖x‖ ^ 2 : ℝ) : ℂ) * star ((gaussJastrowPoly N g P₁).extend x) *
          (gaussJastrowPoly N g P₂).extend x) +
          ((2 * calogeroCoupling N g + (N : ℝ) + 2 * (l₁ : ℝ) : ℝ) : ℂ) *
            (star ((gaussJastrowPoly N g P₁).extend x) *
              (gaussJastrowPoly N g P₂).extend x) := funext fun x ↦ by
      rw [h1 x, star_mul, Complex.star_def, Complex.conj_ofReal, ← hG₁, ← hG₂]
      push_cast; ring
    rw [heq, integral_add hint2_neg (hint0.const_mul _), integral_neg, integral_const_mul]
  have hR : (∫ x, star ((gaussFun N * (calogeroJastrowFun N g * H₁)).extend x) *
        (momSqOp N g (gaussFun N * (calogeroJastrowFun N g * H₂))).extend x) =
      (-∫ x, ((‖x‖ ^ 2 : ℝ) : ℂ) * star ((gaussJastrowPoly N g P₁).extend x) *
          (gaussJastrowPoly N g P₂).extend x) +
        ((2 * calogeroCoupling N g + (N : ℝ) + 2 * (l₂ : ℝ) : ℝ) : ℂ) *
          (∫ x, star ((gaussJastrowPoly N g P₁).extend x) *
            (gaussJastrowPoly N g P₂).extend x) := by
    have heq : (fun x ↦ star ((gaussFun N * (calogeroJastrowFun N g * H₁)).extend x) *
          (momSqOp N g (gaussFun N * (calogeroJastrowFun N g * H₂))).extend x) =
        fun x ↦ -(((‖x‖ ^ 2 : ℝ) : ℂ) * star ((gaussJastrowPoly N g P₁).extend x) *
          (gaussJastrowPoly N g P₂).extend x) +
          ((2 * calogeroCoupling N g + (N : ℝ) + 2 * (l₂ : ℝ) : ℝ) : ℂ) *
            (star ((gaussJastrowPoly N g P₁).extend x) *
              (gaussJastrowPoly N g P₂).extend x) := funext fun x ↦ by
      rw [h2 x, ← hG₁, ← hG₂]; push_cast; ring
    rw [heq, integral_add hint2_neg (hint0.const_mul _), integral_neg, integral_const_mul]
  rw [hL, hR] at hsym
  have hdiff : ((2 * (l₁ : ℝ) - 2 * (l₂ : ℝ) : ℝ) : ℂ) *
      (∫ x, star ((gaussJastrowPoly N g P₁).extend x) *
        (gaussJastrowPoly N g P₂).extend x) = 0 := by
    set S2 := ∫ x, ((‖x‖ ^ 2 : ℝ) : ℂ) * star ((gaussJastrowPoly N g P₁).extend x) *
      (gaussJastrowPoly N g P₂).extend x
    set J := ∫ x, star ((gaussJastrowPoly N g P₁).extend x) * (gaussJastrowPoly N g P₂).extend x
    have hsub : (-S2 + ((2 * calogeroCoupling N g + (N : ℝ) + 2 * (l₁ : ℝ) : ℝ) : ℂ) * J) -
        (-S2 + ((2 * calogeroCoupling N g + (N : ℝ) + 2 * (l₂ : ℝ) : ℝ) : ℂ) * J) = 0 :=
      sub_eq_zero.mpr hsym
    have hcoeff : ((2 * (l₁ : ℝ) - 2 * (l₂ : ℝ) : ℝ) : ℂ) =
        ((2 * calogeroCoupling N g + (N : ℝ) + 2 * (l₁ : ℝ) : ℝ) : ℂ) -
          ((2 * calogeroCoupling N g + (N : ℝ) + 2 * (l₂ : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub]; congr 1; ring
    calc ((2 * (l₁ : ℝ) - 2 * (l₂ : ℝ) : ℝ) : ℂ) * J
        = (((2 * calogeroCoupling N g + (N : ℝ) + 2 * (l₁ : ℝ) : ℝ) : ℂ) -
            ((2 * calogeroCoupling N g + (N : ℝ) + 2 * (l₂ : ℝ) : ℝ) : ℂ)) * J := by
          rw [hcoeff]
      _ = (-S2 + ((2 * calogeroCoupling N g + (N : ℝ) + 2 * (l₁ : ℝ) : ℝ) : ℂ) * J) -
            (-S2 + ((2 * calogeroCoupling N g + (N : ℝ) + 2 * (l₂ : ℝ) : ℝ) : ℂ) * J) := by
          ring
      _ = 0 := hsub
  have hne : ((2 * (l₁ : ℝ) - 2 * (l₂ : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    have hlt : (l₁ : ℝ) ≠ (l₂ : ℝ) := Nat.cast_injective.ne hl
    intro h; apply hlt; linarith
  have hgauss_zero : (∫ x, star ((gaussJastrowPoly N g P₁).extend x) *
      (gaussJastrowPoly N g P₂).extend x) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hne
  rcases nonempty_regDomain (by omega : 1 ≤ N) with ⟨x₀, hx₀⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin N)) := ⟨⟨x₀, 0, (mem_regDomain_iff.mp hx₀).1⟩⟩
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint0] at hgauss_zero
  let q : ℝ := (N : ℝ) - 1 + 2 * calogeroCoupling N g + (l₁ : ℝ) + (l₂ : ℝ)
  have hq : -1 < q := by
    have hc : 0 ≤ calogeroCoupling N g := by
      rw [calogeroCoupling_def]
      have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
      positivity
    dsimp [q]; linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN,
      Nat.cast_nonneg (α := ℝ) l₁, Nat.cast_nonneg (α := ℝ) l₂]
  have hpol : (∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) •
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          star ((gaussJastrowPoly N g P₁).extend (r • (u : EuclideanSpace ℝ (Fin N)))) *
            (gaussJastrowPoly N g P₂).extend (r • (u : EuclideanSpace ℝ (Fin N)))
              ∂volume.toSphere) =
      ((∫ r in Set.Ioi (0 : ℝ), r ^ q * Real.exp (-r ^ 2) : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          star (A₁.extend (u : EuclideanSpace ℝ (Fin N))) *
            A₂.extend (u : EuclideanSpace ℝ (Fin N)) ∂volume.toSphere := by
    have hinner (r : ℝ) (hr : 0 < r) :
        r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) •
          (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
            star ((gaussJastrowPoly N g P₁).extend (r • (u : EuclideanSpace ℝ (Fin N)))) *
              (gaussJastrowPoly N g P₂).extend (r • (u : EuclideanSpace ℝ (Fin N)))
                ∂volume.toSphere) =
          ((r ^ q * Real.exp (-r ^ 2) : ℝ) : ℂ) *
            ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
              star (A₁.extend (u : EuclideanSpace ℝ (Fin N))) *
                A₂.extend (u : EuclideanSpace ℝ (Fin N)) ∂volume.toSphere := by
      have hu_eq : ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ∂volume.toSphere,
          star ((gaussJastrowPoly N g P₁).extend (r • (u : EuclideanSpace ℝ (Fin N)))) *
            (gaussJastrowPoly N g P₂).extend (r • (u : EuclideanSpace ℝ (Fin N))) =
          ((r ^ (2 * calogeroCoupling N g + (l₁ : ℝ) + (l₂ : ℝ)) * Real.exp (-r ^ 2) : ℝ) : ℂ) *
            (star (A₁.extend (u : EuclideanSpace ℝ (Fin N))) *
              A₂.extend (u : EuclideanSpace ℝ (Fin N))) := by
        filter_upwards [ae_toSphere_mem_regDomain (by omega : 1 ≤ N)] with u hu
        have hru : r • (u : EuclideanSpace ℝ (Fin N)) ∈ regDomain N :=
          mem_regDomain_smul hu hr.ne'
        have hu1 : ‖(u : EuclideanSpace ℝ (Fin N))‖ = 1 := by simp
        have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin N))‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, hu1, mul_one]
        rw [hG₁, hG₂, hA₁, hA₂]
        simp only [RegFun.extend_mul, gaussFun_apply_of_mem hru, radPowFun_apply_of_mem _ hru,
          hnorm, hs₁ hr, hs₂ hr, star_mul, Complex.star_def, Complex.conj_ofReal]
        have he1 : ((Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) * ((Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) =
            ((Real.exp (-r ^ 2) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
        have hr1 : ((r ^ (calogeroCoupling N g + (l₁ : ℝ)) : ℝ) : ℂ) *
              ((r ^ (calogeroCoupling N g + (l₂ : ℝ)) : ℝ) : ℂ) =
            ((r ^ (2 * calogeroCoupling N g + (l₁ : ℝ) + (l₂ : ℝ)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.rpow_add hr]; congr 2; ring
        rw [Complex.ofReal_mul]
        calc (starRingEnd ℂ) (A₁.extend (u : _)) * ↑(r ^ (calogeroCoupling N g + (l₁ : ℝ))) *
                ↑(Real.exp (-r ^ 2 / 2)) *
              (↑(Real.exp (-r ^ 2 / 2)) *
                (↑(r ^ (calogeroCoupling N g + (l₂ : ℝ))) * A₂.extend (u : _)))
            = (↑(Real.exp (-r ^ 2 / 2)) * ↑(Real.exp (-r ^ 2 / 2))) *
                (↑(r ^ (calogeroCoupling N g + (l₁ : ℝ))) *
                  ↑(r ^ (calogeroCoupling N g + (l₂ : ℝ)))) *
                ((starRingEnd ℂ) (A₁.extend (u : _)) * A₂.extend (u : _)) := by ring
          _ = ↑(Real.exp (-r ^ 2)) *
                ↑(r ^ (2 * calogeroCoupling N g + (l₁ : ℝ) + (l₂ : ℝ))) *
                ((starRingEnd ℂ) (A₁.extend (u : _)) * A₂.extend (u : _)) := by rw [he1, hr1]
          _ = ↑(r ^ (2 * calogeroCoupling N g + (l₁ : ℝ) + (l₂ : ℝ))) *
                ↑(Real.exp (-r ^ 2)) *
                ((starRingEnd ℂ) (A₁.extend (u : _)) * A₂.extend (u : _)) := by ring
      rw [integral_congr_ae hu_eq, integral_const_mul, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, finrank_euclideanSpace_fin, ← Real.rpow_natCast r (N - 1),
        ← mul_assoc, ← Real.rpow_add hr, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      congr 2; dsimp [q]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
    congr 1
    exact integral_complex_ofReal
  rw [hpol] at hgauss_zero
  have hrad_pos : 0 < ∫ r in Set.Ioi (0 : ℝ), r ^ q * Real.exp (-r ^ 2) := by
    rw [show (fun r : ℝ ↦ r ^ q * Real.exp (-r ^ 2)) = fun r ↦ r ^ q * Real.exp (-r ^ (2 : ℝ))
      from funext fun r ↦ by rw [Real.rpow_two], integral_rpow_mul_exp_neg_rpow two_pos hq]
    exact mul_pos one_half_pos (Real.Gamma_pos_of_pos (by linarith))
  exact (mul_eq_zero.mp hgauss_zero).resolve_left (Complex.ofReal_ne_zero.mpr hrad_pos.ne')

private lemma radPowFun_add_cancel' {N : ℕ} (a b : ℝ) (h : a + b = 0) :
    radPowFun N a * radPowFun N b = 1 := by
  apply RegFun.ext_mem; intro x hx
  rw [RegFun.extend_mul, radPowFun_apply_of_mem _ hx, radPowFun_apply_of_mem _ hx,
    RegFun.extend_one_of_mem hx, ← Complex.ofReal_mul,
    ← Real.rpow_add (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1), h, Real.rpow_zero,
    Complex.ofReal_one]

/-- Unit-sphere orthogonality of deformed spherical harmonics `h_m` for distinct orbital degrees
`l_1 ≠ l_2` (`2 ≤ N`, `0 ≤ g`, `dynCoul-archiv-final.tex:1037, 1256`). -/
theorem integral_toSphere_angHarmFun_eq_zero_of_ne {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    {m₁ m₂ : Fin N → ℕ} (hm : ∑ i : Fin N, m₁ i ≠ ∑ i : Fin N, m₂ i) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      star ((angHarmFun N g m₁).extend (u : EuclideanSpace ℝ (Fin N))) *
        (angHarmFun N g m₂).extend (u : EuclideanSpace ℝ (Fin N)) ∂volume.toSphere = 0 := by
  obtain ⟨P₁, _, hP₁⟩ := deformedHarmonicFun_eq_mvPolyRegFun N g m₁
  obtain ⟨P₂, _, hP₂⟩ := deformedHarmonicFun_eq_mvPolyRegFun N g m₂
  have hreg (m : Fin N → ℕ) : calogeroJastrowFun N g * deformedHarmonicFun N g m =
      radPowFun N (calogeroCoupling N g + ((∑ i : Fin N, m i : ℕ) : ℝ)) *
        angHarmFun N g m := by
    rw [angHarmFun_def, ← mul_assoc, radPowFun_add_cancel' _ _ (add_neg_cancel _), one_mul]
  exact integral_toSphere_harm_eq_zero_of_ne hN hg hm hP₁ hP₂
    (momSqOp_calogeroJastrow_mul_deformedHarmonicFun N g m₁)
    (momSqOp_calogeroJastrow_mul_deformedHarmonicFun N g m₂)
    (eulerOp_calogeroJastrow_mul_deformedHarmonicFun N g m₁)
    (eulerOp_calogeroJastrow_mul_deformedHarmonicFun N g m₂)
    (hreg m₁) (hreg m₂) (fun ht x ↦ angHarmFun_smul g m₁ ht x)
    (fun ht x ↦ angHarmFun_smul g m₂ ht x)

/-- Unit-sphere orthogonality of symmetrized deformed harmonics `h^{\mathrm{sym}}_k` for distinct
orbital degrees `l_1 ≠ l_2` (`2 ≤ N`, `0 ≤ g`). -/
theorem integral_toSphere_symAngHarmFun_eq_zero_of_ne {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    {k₁ k₂ : Fin N → ℕ} (hk : symOrbitalDeg k₁ ≠ symOrbitalDeg k₂) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      star ((symAngHarmFun N g k₁).extend (u : EuclideanSpace ℝ (Fin N))) *
        (symAngHarmFun N g k₂).extend (u : EuclideanSpace ℝ (Fin N)) ∂volume.toSphere = 0 := by
  obtain ⟨P₁, _, _, hP₁⟩ := symDeformedHarmonicFun_eq_mvPolyRegFun N g k₁
  obtain ⟨P₂, _, _, hP₂⟩ := symDeformedHarmonicFun_eq_mvPolyRegFun N g k₂
  have hreg (k : Fin N → ℕ) : calogeroJastrowFun N g * symDeformedHarmonicFun N g k =
      radPowFun N (calogeroCoupling N g + (symOrbitalDeg k : ℝ)) * symAngHarmFun N g k := by
    rw [symAngHarmFun_def, ← mul_assoc, radPowFun_add_cancel' _ _ (add_neg_cancel _), one_mul]
  exact integral_toSphere_harm_eq_zero_of_ne hN hg hk hP₁ hP₂
    (momSqOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k₁)
    (momSqOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k₂)
    (eulerOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k₁)
    (eulerOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k₂)
    (hreg k₁) (hreg k₂) (fun ht x ↦ symAngHarmFun_smul g k₁ ht x)
    (fun ht x ↦ symAngHarmFun_smul g k₂ ht x)

end
end Papers.arxiv_2603_21325
