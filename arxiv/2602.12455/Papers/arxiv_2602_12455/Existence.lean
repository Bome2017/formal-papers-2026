module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Alizadeh, F. Lara, "Existence Results
   and KKT Optimality Conditions for Generalized Quasiconvex Functions", arXiv:2602.12455,
   https://arxiv.org/abs/2602.12455. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12455/README.md.
-/

public import Papers.arxiv_2602_12455.Defs
public import PaperLib.Analysis.Convex.PerspectiveRecession
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Data.EReal.Operations

/-!
# Existence and Compactness of Global Minimizers for $e$-Quasiconvex Functions

Formalization of Section 2.2 ($q$-asymptotic function and coercivity) and Section 4 (`Theorem 12`,
`Remark 13.5`, sublevel cone $K_q(f, e)$, and `Proposition 14`) of Alizadeh–Lara
(`arXiv:2602.12455`).

## Main declarations

* `Papers.arxiv_2602_12455.IsCoercive`,
  `Papers.arxiv_2602_12455.isCoercive_iff_tendsto_atTop`,
  `Papers.arxiv_2602_12455.qAsymptoticFun`,
  `Papers.arxiv_2602_12455.qAsymptoticFun_eq_sSup_dom`:
  coercivity and the $q$-asymptotic function $f^\infty_q$ (`AL-2026.tex:225-240`).
* `Papers.arxiv_2602_12455.exists_and_isCompact_argmin_of_asymptoticCone`,
  `Papers.arxiv_2602_12455.exists_and_isCompact_argmin`: `Theorem 12`,
  proving nonemptiness and compactness of `argmin f` on finite-dimensional real normed spaces.
* `Papers.arxiv_2602_12455.qAsymptoticFun_pos_of_nonempty_isBounded_argmin`,
  `Papers.arxiv_2602_12455.exists_and_isCompact_argmin_iff_qAsymptoticFun_pos`: `Remark 13.5`
  (`\eqref{char:qasymptotic}`).
* `Papers.arxiv_2602_12455.sublevelConeKq`,
  `Papers.arxiv_2602_12455.qAsymptoticFun_add_erealIndicator`,
  `Papers.arxiv_2602_12455.qAsymptoticFun_add_erealIndicator_asymptoticCone`,
  `Papers.arxiv_2602_12455.exists_and_isCompact_argminOn_of_indicator`,
  `Papers.arxiv_2602_12455.exists_and_isCompact_argminOn`: sublevel cone $K_q(f, e)$ and
  repaired constrained existence theorems (`Proposition 14`).

## Source correspondence

Read against `AL-2026.tex`:
* Section 2.2 (`AL-2026.tex:225-250`): `IsCoercive`, `isCoercive_iff_tendsto_atTop`,
  `qAsymptoticFun`, `qAsymptoticFun_eq_sSup_dom`.
* Theorem 12 (`\label{exist:result1}`, `AL-2026.tex:535-583`):
  `exists_and_isCompact_argmin_of_asymptoticCone`, `exists_and_isCompact_argmin`.
* Remark 13.5 (`AL-2026.tex:634-636`, `\eqref{char:qasymptotic}`):
  `qAsymptoticFun_pos_of_nonempty_isBounded_argmin`,
  `exists_and_isCompact_argmin_iff_qAsymptoticFun_pos`.
* Equation `\eqref{set:Kq}` and Proposition 14 (`\label{suff:constraint}`, `AL-2026.tex:648-679`):
  `sublevelConeKq`, `qAsymptoticFun_add_erealIndicator`,
  `qAsymptoticFun_add_erealIndicator_asymptoticCone`,
  `exists_and_isCompact_argminOn_of_indicator`, `exists_and_isCompact_argminOn`.

## Formalization Notes

* In Proposition 14 (`\label{suff:constraint}`, `AL-2026.tex:652-679`), the statement assumes
  `Ω ⊆ dom f` with `Ω^∞ ∩ K_q(f, e) = {0}` and concludes that `argmin_Ω f` is nonempty and
  compact (and line 671 writes `d ∈ Ω` instead of `d ∈ Ω^∞`). When `Ω` is a proper subset of
  `dom f`, `K_q(f, e)` does not penalize directions leaving `Ω` along which `f` stays constant
  or decreases outside `Ω` (counterexample `f(x) = min x 0`, `Ω = [0, ∞)` in
  `Papers.arxiv_2602_12455.Examples`). Both valid formulations are proved here:
  `exists_and_isCompact_argminOn` (when `dom f = Ω`) and
  `exists_and_isCompact_argminOn_of_indicator` (using `K_q(f + ι_Ω, e) = {0}`).
-/

public section

namespace Papers.arxiv_2602_12455

open Filter Set Topology

/-! ### $q$-Asymptotic Function and Coercivity -/

section AsymptoticDefs

variable {E : Type*}

/-- Coercivity of `f : E → EReal` defined via boundedness of every sublevel set
`S_λ(f) = {x | f x ≤ λ}` (`AL-2026.tex:225-227`). -/
def IsCoercive [PseudoMetricSpace E] (f : E → EReal) : Prop :=
  ∀ lam : ℝ, Bornology.IsBounded (sublevelSet f lam)

/-- Definitional unfolding of `IsCoercive`. -/
theorem isCoercive_def [PseudoMetricSpace E] (f : E → EReal) :
    IsCoercive f = ∀ lam : ℝ, Bornology.IsBounded (sublevelSet f lam) := (rfl)

/-- Characterization of `IsCoercive`. -/
@[simp, grind =] theorem isCoercive_iff [PseudoMetricSpace E] {f : E → EReal} :
    IsCoercive f ↔ ∀ lam : ℝ, Bornology.IsBounded (sublevelSet f lam) := (Iff.rfl)

/-- Equivalence between sublevel-set boundedness and `f x → +∞` as `‖x‖ → +∞`
(`AL-2026.tex:225-227`). -/
theorem isCoercive_iff_tendsto_atTop [NormedAddCommGroup E] {f : E → EReal}
    (hf_proper : TauCeti.IsProper f) :
    IsCoercive f ↔ Filter.Tendsto f (Filter.comap norm Filter.atTop) (nhds ⊤) := by
  constructor
  · intro hcoerc
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun _ h ↦ absurd h not_top_lt⟩
    rcases eq_or_ne a ⊥ with rfl | ha_bot
    · exact Eventually.of_forall fun x ↦ bot_lt_iff_ne_bot.2 (hf_proper.ne_bot x)
    · lift a to ℝ using ⟨ha.ne, ha_bot⟩
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hcoerc a)
      rw [eventually_comap]
      refine eventually_atTop.2 ⟨max R 0 + 1, fun b hb x hbx ↦ ?_⟩
      by_contra! hle
      have hleR := hR x (mem_sublevelSet_iff.2 hle)
      linarith [le_max_left R 0, show max R 0 + 1 ≤ ‖x‖ from hbx ▸ hb]
  · intro htend lam
    have hev := htend.eventually (eventually_gt_nhds (EReal.coe_lt_top lam))
    rw [eventually_comap] at hev
    obtain ⟨R, hR⟩ := eventually_atTop.1 hev
    refine isBounded_iff_forall_norm_le.2 ⟨max R 0, fun x hx ↦ ?_⟩
    by_contra! hgtR
    have hR_le : R ≤ ‖x‖ := le_of_lt ((le_max_left R 0).trans_lt hgtR)
    have hlt := hR ‖x‖ hR_le x rfl
    exact not_lt_of_ge (mem_sublevelSet_iff.1 hx) hlt

/-- The $q$-asymptotic function `f^∞_q` (`\eqref{asint:supq}`, `AL-2026.tex:238-240`). -/
noncomputable def qAsymptoticFun [Add E] [SMul ℝ E] (f : E → EReal) (u : E) : EReal :=
  TauCeti.recessionFun f u

/-- Definitional unfolding of `qAsymptoticFun`. -/
theorem qAsymptoticFun_def [Add E] [SMul ℝ E] (f : E → EReal) (u : E) :
    qAsymptoticFun f u = TauCeti.recessionFun f u := (rfl)

/-- Evaluation of `qAsymptoticFun` as `TauCeti.recessionFun`. -/
@[simp, grind =] theorem qAsymptoticFun_apply [Add E] [SMul ℝ E] (f : E → EReal) (u : E) :
    qAsymptoticFun f u = TauCeti.recessionFun f u := (rfl)

/-- Explicit supremum representation of `qAsymptoticFun f u` over `dom f` and `t > 0`
(`\eqref{asint:supq}`). -/
theorem qAsymptoticFun_eq_sSup_dom [Add E] [SMul ℝ E] (f : E → EReal) (u : E) :
    qAsymptoticFun f u =
      sSup {q : EReal | ∃ x : E, f x ≠ ⊤ ∧ f x ≠ ⊥ ∧
        ∃ t : ℝ, 0 < t ∧ q = ((t⁻¹ : ℝ) : EReal) * (f (x + t • u) - (f x).toReal)} :=
  TauCeti.recessionFun_def f u

end AsymptoticDefs

/-! ### Unconstrained Existence and Compactness (Theorem 12) -/

section UnconstrainedExistence

private theorem exists_strictMono_norm_gt {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} (hx : ¬ Bornology.IsBounded (Set.range x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, (n + 1 : ℝ) < ‖x (φ n)‖ := by
  classical
  have hunb : ∀ C : ℝ, ∃ k : ℕ, C < ‖x k‖ := fun C ↦ by
    by_contra h; push Not at h
    exact hx (isBounded_iff_forall_norm_le.2 ⟨C, forall_mem_range.2 h⟩)
  choose step hstep using hunb
  let bound (n prev : ℕ) : ℝ :=
    max (n + 2 : ℝ) ((Finset.range (prev + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
      fun i ↦ ‖x i‖)
  let φ : ℕ → ℕ := Nat.rec (step 1) fun n prev ↦ step (bound n prev)
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_⟩
  · set B : ℝ := bound n (φ n)
    have hgt : B < ‖x (step B)‖ := hstep B
    change φ n < step B
    by_contra hle; push Not at hle
    have hleB : ‖x (step B)‖ ≤ B :=
      (Finset.le_sup' (fun i ↦ ‖x i‖)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hle))).trans (le_max_right _ _)
    linarith
  · cases n with
    | zero => simpa [φ] using hstep 1
    | succ n =>
      set B : ℝ := bound n (φ n)
      have hgt : B < ‖x (step B)‖ := hstep B
      have hle : ((n + 1 : ℕ) + 1 : ℝ) ≤ B := by
        push_cast
        linarith [le_max_left (n + 2 : ℝ)
          ((Finset.range (φ n + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ fun i ↦ ‖x i‖)]
      exact hle.trans_lt hgt

private theorem exists_dir_recession_le_of_unbounded_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal} {e : E → E → EReal}
    (hf_lsc : LowerSemicontinuous f)
    (hf_eqcx : IsEQuasiconvex e f) (he_usc : UpperSemicontinuous (Function.uncurry e))
    (he_hom : ∀ (lam : ℝ) (x y : E), 0 ≤ lam → e (lam • x) (lam • y) = (lam : EReal) * e x y)
    {x : ℕ → E} (hx_dom : ∀ k : ℕ, f (x k) ≠ ⊤)
    (hx_unbdd : ¬ Bornology.IsBounded (Set.range x))
    {L : EReal} (hlim : Tendsto (fun k ↦ f (x k)) atTop (nhds L))
    (hL_le : ∀ y : E, L ≤ f y) :
    ∃ u ∈ asymptoticCone ℝ {z : E | f z ≠ ⊤}, u ≠ 0 ∧ qAsymptoticFun f u ≤ e u 0 := by
  obtain ⟨φ, hφ_mono, hφ_norm⟩ := exists_strictMono_norm_gt hx_unbdd
  let y : ℕ → E := fun n ↦ x (φ n)
  have hy_norm_pos : ∀ n, 0 < ‖y n‖ := fun n ↦
    lt_trans (by positivity : (0 : ℝ) < (n + 1 : ℝ)) (hφ_norm n)
  have hy_norm_top : Tendsto (fun n ↦ ‖y n‖) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hφ_norm n).le)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hfy_lim : Tendsto (fun n ↦ f (y n)) atTop (nhds L) := hlim.comp hφ_mono.tendsto_atTop
  let w : ℕ → E := fun n ↦ ‖y n‖⁻¹ • y n
  have hw_sphere : ∀ n, w n ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hy_norm_pos n).le),
      inv_mul_cancel₀ (hy_norm_pos n).ne']
  obtain ⟨u, hu_mem, ψ, hψ_mono, hu_lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hw_sphere
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu_mem; norm_num at hu_mem
  let z : ℕ → E := fun n ↦ y (ψ n)
  let un : ℕ → E := fun n ↦ w (ψ n)
  have hz_norm_pos : ∀ n, 0 < ‖z n‖ := fun n ↦ hy_norm_pos (ψ n)
  have hz_norm_top : Tendsto (fun n ↦ ‖z n‖) atTop atTop := hy_norm_top.comp hψ_mono.tendsto_atTop
  have hfz_lim : Tendsto (fun n ↦ f (z n)) atTop (nhds L) := hfy_lim.comp hψ_mono.tendsto_atTop
  have hu_cone : u ∈ asymptoticCone ℝ {p : E | f p ≠ ⊤} := by
    rw [mem_asymptoticCone_iff]
    have hsmul_lim :
        Tendsto (fun n ↦ ‖z n‖ • un n) atTop (AffineSpace.asymptoticNhds ℝ E u) :=
      hz_norm_top.atTop_smul_nhds_tendsto_asymptoticNhds hu_lim
    have hz_eq_smul : (fun n ↦ ‖z n‖ • un n) = z := by
      ext n
      exact smul_inv_smul₀ (hz_norm_pos n).ne' (z n)
    rw [hz_eq_smul] at hsmul_lim
    exact hsmul_lim.frequently (Frequently.of_forall fun n ↦ hx_dom (φ (ψ n)))
  refine ⟨u, hu_cone, hu_ne, ?_⟩
  rw [qAsymptoticFun_def, TauCeti.recessionFun_le_iff]
  intro y₀ hy₀_top hy₀_bot t ht
  suffices hmain : f (y₀ + t • u) ≤ f y₀ + (t : EReal) * e u 0 by
    have hsub : f (y₀ + t • u) - (f y₀).toReal ≤ (t : EReal) * e u 0 := by
      rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
        add_comm ((t : EReal) * e u 0), EReal.coe_toReal hy₀_top hy₀_bot]
      exact hmain
    have hmul := mul_le_mul_of_nonneg_left hsub (EReal.coe_nonneg.2 (inv_pos.2 ht).le)
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ht.ne', EReal.coe_one, one_mul] at hmul
  by_cases he_top : e u 0 = ⊤
  · rw [he_top, EReal.coe_mul_top_of_pos ht, EReal.add_top_of_ne_bot hy₀_bot]; exact le_top
  · have he_bot : e u 0 ≠ ⊥ := hf_eqcx.isErrorBifunction.ne_bot u 0
    set r₀ : ℝ := (f y₀).toReal
    set c₀ : ℝ := (e u 0).toReal
    have hr₀ : f y₀ = (r₀ : EReal) := (EReal.coe_toReal hy₀_top hy₀_bot).symm
    have hc₀ : e u 0 = (c₀ : EReal) := (EReal.coe_toReal he_top he_bot).symm
    have hc₀_nonneg : 0 ≤ c₀ := EReal.coe_nonneg.1 (hc₀ ▸ hf_eqcx.isErrorBifunction.nonneg u 0)
    rw [hr₀, hc₀, ← EReal.coe_mul, ← EReal.coe_add]
    refine EReal.le_of_forall_lt_iff_le.1 fun a ha ↦ ?_
    set ε : ℝ := a - (r₀ + t * c₀)
    have hε : 0 < ε := by have ha' := EReal.coe_lt_coe_iff.1 ha; dsimp [ε]; linarith
    let lam : ℕ → ℝ := fun n ↦ t / ‖z n‖
    have hlam_lim : Tendsto lam atTop (nhds 0) := tendsto_const_nhds.div_atTop hz_norm_top
    have hinv_y₀ : Tendsto (fun n ↦ ‖z n‖⁻¹ • y₀) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hz_norm_top).smul_const y₀
    let p : ℕ → E := fun n ↦ (1 - lam n) • y₀ + t • un n
    have hp_lim : Tendsto p atTop (nhds (y₀ + t • u)) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlam_lim).smul_const y₀
      simpa using h1.add (hu_lim.const_smul t)
    have hmax_lim : Tendsto (fun n ↦ max (f (z n)) (f y₀)) atTop (nhds (f y₀)) := by
      have h : Tendsto (fun n ↦ max (f (z n)) (f y₀)) atTop (nhds (max L (f y₀))) :=
        (Continuous.max continuous_id (continuous_const (y := f y₀))).continuousAt.tendsto.comp
          hfz_lim
      rwa [max_eq_right (hL_le y₀)] at h
    have hev_max : ∀ᶠ n in atTop, max (f (z n)) (f y₀) < ((r₀ + ε / 2 : ℝ) : EReal) :=
      hmax_lim.eventually (eventually_lt_nhds (by rw [hr₀, EReal.coe_lt_coe_iff]; linarith))
    have hev_e : ∀ᶠ n in atTop,
        Function.uncurry e (un n, ‖z n‖⁻¹ • y₀) < ((c₀ + ε / (2 * t) : ℝ) : EReal) := by
      have hpair : Tendsto (fun n ↦ (un n, ‖z n‖⁻¹ • y₀)) atTop (nhds (u, (0 : E))) :=
        hu_lim.prodMk_nhds hinv_y₀
      have hopen : IsOpen {q : E × E | Function.uncurry e q < ((c₀ + ε / (2 * t) : ℝ) : EReal)} :=
        upperSemicontinuous_iff_isOpen_preimage.1 he_usc _
      exact hpair.eventually (hopen.mem_nhds (by
        change e u 0 < _; rw [hc₀, EReal.coe_lt_coe_iff]
        have : 0 < ε / (2 * t) := by positivity
        linarith))
    have hev_lam : ∀ᶠ n in atTop, 0 < lam n ∧ lam n < 1 :=
      (hlam_lim.eventually (eventually_lt_nhds zero_lt_one)).mono fun n hn ↦
        ⟨div_pos ht (hz_norm_pos n), hn⟩
    have hev_bound : ∀ᶠ n in atTop, f (p n) ≤ (a : EReal) := by
      filter_upwards [hev_max, hev_e, hev_lam] with n hmax he_lt ⟨hlam0, hlam1⟩
      have hp_eq : p n = lam n • z n + (1 - lam n) • y₀ := by
        have htz : lam n • z n = t • un n := by
          simp only [lam, un, w, div_eq_mul_inv, mul_smul]; rw [smul_comm]
        rw [htz, add_comm]
      have hq := hf_eqcx.ineq (x := z n) (y := y₀) hlam0 hlam1
      rw [← hp_eq] at hq
      have hzn_eq : z n = ‖z n‖ • un n := (smul_inv_smul₀ (hz_norm_pos n).ne' (z n)).symm
      have hy₀_eq : y₀ = ‖z n‖ • (‖z n‖⁻¹ • y₀) := (smul_inv_smul₀ (hz_norm_pos n).ne' y₀).symm
      have he_scale : e (z n) y₀ = (‖z n‖ : EReal) * e (un n) (‖z n‖⁻¹ • y₀) := by
        conv_lhs => rw [hzn_eq, hy₀_eq]
        exact he_hom ‖z n‖ (un n) (‖z n‖⁻¹ • y₀) (norm_nonneg _)
      rw [he_scale] at hq
      have hcoeff_eq :
          ((lam n * (1 - lam n) : ℝ) : EReal) * ((‖z n‖ : EReal) * e (un n) (‖z n‖⁻¹ • y₀)) =
            ((t * (1 - lam n) : ℝ) : EReal) * e (un n) (‖z n‖⁻¹ • y₀) := by
        rw [← mul_assoc, ← EReal.coe_mul]; congr 2; dsimp [lam]; field_simp [(hz_norm_pos n).ne']
      rw [hcoeff_eq] at hq
      have h1lam : 0 ≤ 1 - lam n := sub_nonneg.2 hlam1.le
      have hterm2 :
          ((t * (1 - lam n) : ℝ) : EReal) * e (un n) (‖z n‖⁻¹ • y₀) ≤
            ((t * (1 - lam n) * (c₀ + ε / (2 * t)) : ℝ) : EReal) := by
        rw [EReal.coe_mul]
        exact mul_le_mul_of_nonneg_left he_lt.le (EReal.coe_nonneg.2 (mul_nonneg ht.le h1lam))
      have hsum :
          max (f (z n)) (f y₀) + ((t * (1 - lam n) : ℝ) : EReal) * e (un n) (‖z n‖⁻¹ • y₀) ≤
            (((r₀ + ε / 2) + t * (1 - lam n) * (c₀ + ε / (2 * t)) : ℝ) : EReal) := by
        rw [EReal.coe_add]; exact add_le_add hmax.le hterm2
      refine hq.trans (hsum.trans (EReal.coe_le_coe_iff.2 ?_))
      have hc_pos : 0 ≤ c₀ + ε / (2 * t) := by positivity
      have hprod : t * (1 - lam n) * (c₀ + ε / (2 * t)) ≤ t * 1 * (c₀ + ε / (2 * t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ht.le) hc_pos
      have hcancel : t * 1 * (c₀ + ε / (2 * t)) = t * c₀ + ε / 2 := by field_simp [ht.ne']
      dsimp [ε] at hcancel ⊢; linarith
    exact (hf_lsc.isClosed_preimage (a : EReal)).mem_of_tendsto hp_lim hev_bound

private theorem not_isBounded_of_tendsto_bot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf_proper : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    {x : ℕ → E} (hlim : Tendsto (fun k ↦ f (x k)) atTop (nhds ⊥)) :
    ¬ Bornology.IsBounded (Set.range x) := by
  intro hbdd
  obtain ⟨xbar, _, φ, hφ_mono, hxbar_lim⟩ :=
    hbdd.isCompact_closure.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  have hsub_lim : Tendsto (fun n ↦ f (x (φ n))) atTop (nhds ⊥) := hlim.comp hφ_mono.tendsto_atTop
  have hbot : f xbar = ⊥ :=
    le_bot_iff.1 (EReal.le_of_forall_lt_iff_le.1 fun r _ ↦
      (hf_lsc.isClosed_preimage (r : EReal)).mem_of_tendsto hxbar_lim
        ((hsub_lim.eventually (eventually_lt_nhds (EReal.bot_lt_coe r))).mono fun _ h ↦ h.le))
  exact hf_proper.ne_bot xbar hbot

/-- Asymptotic-cone refinement of **Theorem 12** (`\label{exist:result1}`,
`AL-2026.tex:535-583`): it suffices that `e u 0 < qAsymptoticFun f u` holds for all nonzero
asymptotic directions `u ∈ (dom f)^∞`. -/
theorem exists_and_isCompact_argmin_of_asymptoticCone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal} {e : E → E → EReal}
    (hf_proper : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_eqcx : IsEQuasiconvex e f) (he_usc : UpperSemicontinuous (Function.uncurry e))
    (he_hom : ∀ (lam : ℝ) (x y : E), 0 ≤ lam → e (lam • x) (lam • y) = (lam : EReal) * e x y)
    (hsuff : ∀ u ∈ asymptoticCone ℝ {x : E | f x ≠ ⊤}, u ≠ 0 → e u 0 < qAsymptoticFun f u) :
    (argmin f).Nonempty ∧ IsCompact (argmin f) := by
  set mInf : EReal := sInf (Set.range f)
  obtain ⟨x₀, hx₀⟩ := hf_proper.exists_ne_top
  have hmInf_top : mInf ≠ ⊤ := by
    intro htop; have hle : mInf ≤ f x₀ := sInf_le (mem_range_self x₀)
    rw [htop, top_le_iff] at hle; exact hx₀ hle
  have hmInf_bot : mInf ≠ ⊥ := by
    intro hbot
    have hex : ∀ k : ℕ, ∃ xk : E, f xk < ((-k : ℝ) : EReal) := fun k ↦ by
      rcases sInf_lt_iff.1 (hbot ▸ EReal.bot_lt_coe (-k : ℝ)) with ⟨_, ⟨xk, rfl⟩, hxk⟩
      exact ⟨xk, hxk⟩
    choose x hx using hex
    have hx_dom : ∀ k : ℕ, f (x k) ≠ ⊤ := fun k ↦ (lt_of_lt_of_le (hx k) le_top).ne
    have hlim : Tendsto (fun k ↦ f (x k)) atTop (nhds ⊥) := by
      refine tendsto_order.2 ⟨fun _ h ↦ absurd h not_lt_bot, fun a ha ↦ ?_⟩
      rcases eq_or_ne a ⊤ with rfl | ha_top
      · exact Eventually.of_forall fun k ↦ lt_of_lt_of_le (hx k) le_top
      · lift a to ℝ using ⟨ha_top, ne_bot_of_gt ha⟩
        filter_upwards [eventually_gt_atTop (Nat.ceil (-a))] with k hk
        have hka : -a < (k : ℝ) := (Nat.le_ceil (-a)).trans_lt (Nat.cast_lt.2 hk)
        exact (hx k).trans (EReal.coe_lt_coe_iff.2 (by linarith))
    obtain ⟨u, hu_cone, hu, hle⟩ := exists_dir_recession_le_of_unbounded_tendsto hf_lsc hf_eqcx
      he_usc he_hom hx_dom (not_isBounded_of_tendsto_bot hf_proper hf_lsc hlim)
      hlim (fun _ ↦ bot_le)
    exact not_lt_of_ge hle (hsuff u hu_cone hu)
  set m : ℝ := mInf.toReal
  have hm : mInf = (m : EReal) := (EReal.coe_toReal hmInf_top hmInf_bot).symm
  have hm_le : ∀ y : E, (m : EReal) ≤ f y := fun y ↦ hm ▸ sInf_le (mem_range_self y)
  have hex_seq : ∀ k : ℕ, ∃ xk : E, f xk < ((m + (k + 1 : ℝ)⁻¹ : ℝ) : EReal) := fun k ↦ by
    have hlt : mInf < ((m + (k + 1 : ℝ)⁻¹ : ℝ) : EReal) := by
      rw [hm, EReal.coe_lt_coe_iff]
      have : 0 < (k + 1 : ℝ)⁻¹ := by positivity
      linarith
    rcases sInf_lt_iff.1 hlt with ⟨_, ⟨xk, rfl⟩, hxk⟩; exact ⟨xk, hxk⟩
  choose x hx_ub using hex_seq
  have hx_dom : ∀ k : ℕ, f (x k) ≠ ⊤ := fun k ↦
    (lt_of_lt_of_le (hx_ub k) (EReal.coe_le_coe_iff.2 le_rfl |>.trans le_top)).ne
  have hx_lim : Tendsto (fun k ↦ f (x k)) atTop (nhds (m : EReal)) := by
    refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (hm_le (x k)),
      fun a ha ↦ ?_⟩
    rcases eq_or_ne a ⊤ with rfl | ha_top
    · exact Eventually.of_forall fun k ↦ (hx_ub k).trans (EReal.coe_lt_top _)
    · lift a to ℝ using ⟨ha_top, ne_bot_of_gt ha⟩
      have hinv : Tendsto (fun k : ℕ ↦ m + (k + 1 : ℝ)⁻¹) atTop (nhds m) := by
        simpa using (tendsto_const_nhds (x := m)).add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      filter_upwards [hinv.eventually (eventually_lt_nhds (EReal.coe_lt_coe_iff.1 ha))] with k hk
      exact (hx_ub k).trans (EReal.coe_lt_coe_iff.2 hk)
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    by_contra hunbdd
    obtain ⟨u, hu_cone, hu, hle⟩ := exists_dir_recession_le_of_unbounded_tendsto hf_lsc hf_eqcx
      he_usc he_hom hx_dom hunbdd hx_lim hm_le
    exact not_lt_of_ge hle (hsuff u hu_cone hu)
  obtain ⟨xbar, _, φ, hφ_mono, hxbar_lim⟩ :=
    hx_bdd.isCompact_closure.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  have hsub_lim : Tendsto (fun n ↦ f (x (φ n))) atTop (nhds (m : EReal)) :=
    hx_lim.comp hφ_mono.tendsto_atTop
  have hxbar_le_m : f xbar ≤ (m : EReal) :=
    EReal.le_of_forall_lt_iff_le.1 fun r hr ↦
      (hf_lsc.isClosed_preimage (r : EReal)).mem_of_tendsto hxbar_lim
        ((hsub_lim.eventually (eventually_lt_nhds hr)).mono fun _ h ↦ h.le)
  have hxbar_mem : xbar ∈ argmin f := mem_argmin_iff.2 fun y ↦ hxbar_le_m.trans (hm_le y)
  refine ⟨⟨xbar, hxbar_mem⟩, Metric.isCompact_of_isClosed_isBounded ?_ ?_⟩
  · have heq : argmin f = ⋂ y : E, {w : E | f w ≤ f y} := by ext w; simp [mem_argmin_iff]
    rw [heq]; exact isClosed_iInter fun y ↦ hf_lsc.isClosed_preimage (f y)
  · by_contra hunbdd
    have hex_arg : ∀ k : ℕ, ∃ zk ∈ argmin f, (k : ℝ) < ‖zk‖ := fun k ↦ by
      by_contra h; push Not at h; exact hunbdd (isBounded_iff_forall_norm_le.2 ⟨(k : ℝ), h⟩)
    choose z hz_mem hz_norm using hex_arg
    have hz_dom : ∀ k : ℕ, f (z k) ≠ ⊤ := fun k ↦
      ne_top_of_le_ne_top hx₀ ((mem_argmin_iff.1 (hz_mem k)) x₀)
    have hz_unbdd : ¬ Bornology.IsBounded (Set.range z) := fun hbdd ↦ by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hbdd
      obtain ⟨k, hk⟩ := exists_nat_gt C
      linarith [hC (z k) (mem_range_self k), hz_norm k]
    have hfz_eq : ∀ k : ℕ, f (z k) = (m : EReal) := fun k ↦
      le_antisymm (((mem_argmin_iff.1 (hz_mem k)) xbar).trans hxbar_le_m) (hm_le (z k))
    have hfz_lim : Tendsto (fun k ↦ f (z k)) atTop (nhds (m : EReal)) := by
      simp only [hfz_eq]; exact tendsto_const_nhds
    obtain ⟨u, hu_cone, hu, hle⟩ := exists_dir_recession_le_of_unbounded_tendsto hf_lsc hf_eqcx
      he_usc he_hom hz_dom hz_unbdd hfz_lim hm_le
    exact not_lt_of_ge hle (hsuff u hu_cone hu)

/-- **Theorem 12** (`\label{exist:result1}`, `AL-2026.tex:535-583`): if `f : E → EReal` is proper,
lower semicontinuous, and $e$-quasiconvex on a finite-dimensional real normed space `E` with
respect to an upper semicontinuous positively homogeneous error bifunction `e`, and
`e u 0 < qAsymptoticFun f u` for all `u ≠ 0`, then `argmin f` is nonempty and compact. -/
theorem exists_and_isCompact_argmin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal} {e : E → E → EReal}
    (hf_proper : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_eqcx : IsEQuasiconvex e f) (he_usc : UpperSemicontinuous (Function.uncurry e))
    (he_hom : ∀ (lam : ℝ) (x y : E), 0 ≤ lam → e (lam • x) (lam • y) = (lam : EReal) * e x y)
    (hsuff : ∀ u : E, u ≠ 0 → e u 0 < qAsymptoticFun f u) :
    (argmin f).Nonempty ∧ IsCompact (argmin f) :=
  exists_and_isCompact_argmin_of_asymptoticCone hf_proper hf_lsc hf_eqcx he_usc he_hom
    (fun u _ hu ↦ hsuff u hu)

end UnconstrainedExistence

/-! ### Necessity and Flores-Bazán–Flores-Bazán–Vera Equivalence (Remark 13.5) -/

section Necessity

/-- Necessity direction of **Remark 13.5** (`AL-2026.tex:634-636`, `\eqref{char:qasymptotic}`):
for any proper function `f : E → EReal`, if `argmin f` is nonempty and bounded, then
`0 < qAsymptoticFun f u` for every `u ≠ 0`. -/
theorem qAsymptoticFun_pos_of_nonempty_isBounded_argmin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal}
    (hf_proper : TauCeti.IsProper f)
    (hne : (argmin f).Nonempty) (hbdd : Bornology.IsBounded (argmin f)) :
    ∀ u : E, u ≠ 0 → (0 : EReal) < qAsymptoticFun f u := by
  intro u hu
  by_contra hle; push Not at hle
  obtain ⟨x₀, hx₀_min⟩ := hne
  obtain ⟨z₀, hz₀⟩ := hf_proper.exists_ne_top
  have hx₀_top : f x₀ ≠ ⊤ := ne_top_of_le_ne_top hz₀ ((mem_argmin_iff.1 hx₀_min) z₀)
  have hx₀_bot : f x₀ ≠ ⊥ := hf_proper.ne_bot x₀
  have hray_le : ∀ t : ℝ, 0 < t → f (x₀ + t • u) ≤ f x₀ := fun t ht ↦ by
    have hq := (TauCeti.recessionFun_le_iff.1 hle) x₀ hx₀_top hx₀_bot t ht
    have hsub : f (x₀ + t • u) - (f x₀).toReal ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left hq (EReal.coe_nonneg.2 ht.le)
      rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ht.ne', EReal.coe_one, one_mul,
        mul_zero] at hmul
    have hle_coe : f (x₀ + t • u) ≤ ((f x₀).toReal : EReal) := EReal.sub_nonpos.1 hsub
    rwa [EReal.coe_toReal hx₀_top hx₀_bot] at hle_coe
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbdd
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  set t : ℝ := (|R| + ‖x₀‖ + 1) / ‖u‖
  have ht_pos : 0 < t := by positivity
  have hmem_t : x₀ + t • u ∈ argmin f :=
    mem_argmin_iff.2 fun y ↦ (hray_le t ht_pos).trans ((mem_argmin_iff.1 hx₀_min) y)
  have hnorm_le : ‖x₀ + t • u‖ ≤ R := hR (x₀ + t • u) hmem_t
  have htri : ‖t • u‖ - ‖x₀‖ ≤ ‖x₀ + t • u‖ := by
    simpa [norm_neg] using norm_add_le (x₀ + t • u) (-x₀)
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
  have hmul : t * ‖u‖ = |R| + ‖x₀‖ + 1 := by dsimp [t]; field_simp [hu_pos.ne']
  linarith [le_abs_self R]

/-- **Remark 13.5** (`AL-2026.tex:634-636`, `\eqref{char:qasymptotic}`,
`\cite[Theorem 4.7]{FFB-Vera}`): for a proper lower semicontinuous quasiconvex function `f` on a
finite-dimensional real normed space, `argmin f` is nonempty and compact if and only if
`0 < qAsymptoticFun f u` for every `u ≠ 0`. -/
theorem exists_and_isCompact_argmin_iff_qAsymptoticFun_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf_proper : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_qcx : QuasiconvexOn ℝ {x : E | f x ≠ ⊤} f) :
    ((argmin f).Nonempty ∧ IsCompact (argmin f)) ↔
      ∀ u : E, u ≠ 0 → (0 : EReal) < qAsymptoticFun f u := by
  refine ⟨fun ⟨hne, hcomp⟩ ↦
      qAsymptoticFun_pos_of_nonempty_isBounded_argmin hf_proper hne hcomp.isBounded,
    fun hpos ↦ ?_⟩
  have hzero_eq : IsEQuasiconvex (zeroErrorBifunction E) f :=
    QuasiconvexOn.isEQuasiconvex hf_qcx isErrorBifunction_zero
      (fun _ _ _ _ ↦ by simp [EReal.zero_ne_top])
  have hzero_usc : UpperSemicontinuous (Function.uncurry (zeroErrorBifunction E)) := by
    have hconst : Function.uncurry (zeroErrorBifunction E) = fun _ : E × E ↦ (0 : EReal) := by
      ext p; exact zeroErrorBifunction_apply p.1 p.2
    rw [hconst]
    exact upperSemicontinuous_const
  refine exists_and_isCompact_argmin hf_proper hf_lsc hzero_eq hzero_usc
    (fun lam _ _ _ ↦ by simp [zeroErrorBifunction_apply]) fun u hu ↦ ?_
  simpa [zeroErrorBifunction_apply] using hpos u hu

end Necessity

/-! ### Sublevel Cone $K_q(f, e)$ and Constrained Existence (Proposition 14) -/

section ConstrainedExistence

/-- The sublevel recession cone `K_q(f, e) = {u | qAsymptoticFun f u ≤ e u 0}` (`\eqref{set:Kq}`,
`AL-2026.tex:649`). -/
def sublevelConeKq {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → EReal)
    (e : E → E → EReal) : Set E :=
  {u : E | qAsymptoticFun f u ≤ e u 0}

/-- Definitional unfolding of `sublevelConeKq`. -/
theorem sublevelConeKq_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → EReal)
    (e : E → E → EReal) :
    sublevelConeKq f e = {u : E | qAsymptoticFun f u ≤ e u 0} := (rfl)

/-- Membership characterization for `sublevelConeKq`. -/
@[simp, grind =] theorem mem_sublevelConeKq_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → EReal} {e : E → E → EReal} {u : E} :
    u ∈ sublevelConeKq f e ↔ qAsymptoticFun f u ≤ e u 0 := (Iff.rfl)

/-- Indicator-sum formula for `qAsymptoticFun` on a nonempty domain `Ω = {x | f x ≠ ⊤}`
(`AL-2026.tex:666-675`). -/
theorem qAsymptoticFun_add_erealIndicator {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} (hf : TauCeti.IsProper f) {Ω : Set E}
    (hΩ_ne : Ω.Nonempty) (hdom : {x : E | f x ≠ ⊤} = Ω) (d : E) :
    qAsymptoticFun (fun x ↦ f x + TauCeti.erealIndicator Ω x) d =
      qAsymptoticFun f d + TauCeti.erealIndicator (Set.recessionCone ℝ Ω : Set E) d := by
  classical
  let g : E → EReal := fun x ↦ f x + TauCeti.erealIndicator Ω x
  have hg_eq : ∀ x : E, g x = f x := fun x ↦ by
    by_cases hx : x ∈ Ω
    · simp [g, hx]
    · have htop : f x = ⊤ := by
        by_contra hne; have : x ∈ {x : E | f x ≠ ⊤} := hne; rw [hdom] at this; exact hx this
      simp [g, hx, htop]
  have hq_eq : qAsymptoticFun g d = qAsymptoticFun f d := by
    simp only [qAsymptoticFun_def]; congr 1; exact funext hg_eq
  rw [hq_eq]
  by_cases hd : d ∈ (Set.recessionCone ℝ Ω : Set E)
  · simp [hd]
  · rw [TauCeti.erealIndicator_of_notMem hd]
    have hnot : ¬ ∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t → x + t • d ∈ Ω := by
      simpa [SetLike.mem_coe, Set.mem_recessionCone] using hd
    push Not at hnot
    obtain ⟨x₀, hx₀, t₀, ht₀_nonneg, hx₀_not⟩ := hnot
    have ht₀_pos : 0 < t₀ := by
      rcases eq_or_lt_of_le ht₀_nonneg with rfl | hpos
      · rw [zero_smul, add_zero] at hx₀_not; exact absurd hx₀ hx₀_not
      · exact hpos
    have hx₀_top : f x₀ ≠ ⊤ := by have : x₀ ∈ Ω := hx₀; rw [← hdom] at this; exact this
    have hxt_top : f (x₀ + t₀ • d) = ⊤ := by
      by_contra hne; have : x₀ + t₀ • d ∈ {x : E | f x ≠ ⊤} := hne; rw [hdom] at this
      exact hx₀_not this
    have hmem := TauCeti.mul_sub_toReal_le_recessionFun (d := d) hx₀_top (hf.ne_bot x₀) ht₀_pos
    rw [hxt_top, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 ht₀_pos),
      top_le_iff] at hmem
    have hq_top : qAsymptoticFun f d = ⊤ := hmem
    obtain ⟨x₁, hx₁⟩ := hΩ_ne
    rw [hq_top, EReal.top_add_top]

/-- Indicator-sum formula for `qAsymptoticFun` expressed with `asymptoticCone ℝ Ω`
(`AL-2026.tex:675`). -/
theorem qAsymptoticFun_add_erealIndicator_asymptoticCone {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f : E → EReal} (hf : TauCeti.IsProper f) {Ω : Set E}
    (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hdom : {x : E | f x ≠ ⊤} = Ω) (d : E) :
    qAsymptoticFun (fun x ↦ f x + TauCeti.erealIndicator Ω x) d =
      qAsymptoticFun f d + TauCeti.erealIndicator (asymptoticCone ℝ Ω) d := by
  rw [qAsymptoticFun_add_erealIndicator hf hΩ_ne hdom d,
    ← hΩ_conv.recessionCone_eq_asymptoticCone hΩ_closed hΩ_ne]

/-- Indicator-cone repair of **Proposition 14** (`\label{suff:constraint}`, `AL-2026.tex:652-679`):
when `Ω` is closed and convex with `Ω ∩ dom f ≠ ∅` and `K_q(f + ι_Ω, e) = {0}`, `argminOn f Ω`
is nonempty and compact. -/
theorem exists_and_isCompact_argminOn_of_indicator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    {f : E → EReal} {e : E → E → EReal}
    (hf_proper : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_eqcx : IsEQuasiconvex e f) (he_usc : UpperSemicontinuous (Function.uncurry e))
    (he_hom : ∀ (lam : ℝ) (x y : E), 0 ≤ lam → e (lam • x) (lam • y) = (lam : EReal) * e x y)
    (hΩ_dom : ∃ x₀ ∈ Ω, f x₀ ≠ ⊤)
    (hinter : sublevelConeKq (fun x ↦ f x + TauCeti.erealIndicator Ω x) e = {0}) :
    (argminOn f Ω).Nonempty ∧ IsCompact (argminOn f Ω) := by
  classical
  obtain ⟨x₀, hx₀_mem, hx₀_top⟩ := hΩ_dom
  let g : E → EReal := fun x ↦ f x + TauCeti.erealIndicator Ω x
  have hg_proper : TauCeti.IsProper g :=
    TauCeti.isProper_iff.2 ⟨fun x ↦ ne_bot_of_le_ne_bot (hf_proper.ne_bot x)
      (le_add_of_nonneg_right (TauCeti.erealIndicator_nonneg Ω x)),
      ⟨x₀, by simp [g, hx₀_mem, hx₀_top]⟩⟩
  have hg_lsc : LowerSemicontinuous g := by
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦ ?_
    rcases eq_or_ne a ⊤ with rfl | ha_top
    · have huniv : g ⁻¹' Set.Iic ⊤ = Set.univ := by ext _; simp
      rw [huniv]; exact isClosed_univ
    · have hinter_eq : g ⁻¹' Set.Iic a = Ω ∩ (f ⁻¹' Set.Iic a) := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_inter_iff]
        by_cases hx : x ∈ Ω
        · simp [g, hx]
        · have hg_top : g x = ⊤ := by
            simp [g, hx, EReal.add_top_of_ne_bot (hf_proper.ne_bot x)]
          simp [hx, hg_top, top_le_iff, ha_top]
      rw [hinter_eq]; exact hΩ_closed.inter (hf_lsc.isClosed_preimage a)
  have hg_eqcx : IsEQuasiconvex e g := by
    refine isEQuasiconvex_iff.2 ⟨hf_eqcx.isErrorBifunction,
      fun x y hx hy ↦ ?_, fun x y t ht0 ht1 ↦ ?_⟩
    · exact hf_eqcx.dom_ne_top (fun htop ↦ hx (by simp [g, htop]))
        (fun htop ↦ hy (by simp [g, htop]))
    · have herr : 0 ≤ ((t * (1 - t) : ℝ) : EReal) * e x y :=
        mul_nonneg (EReal.coe_nonneg.2 (mul_nonneg ht0.le (sub_nonneg.2 ht1.le)))
          (hf_eqcx.isErrorBifunction.nonneg x y)
      have herr_ne_bot : ((t * (1 - t) : ℝ) : EReal) * e x y ≠ ⊥ :=
        ne_bot_of_le_ne_bot (by simp) herr
      by_cases hx : x ∈ Ω
      · by_cases hy : y ∈ Ω
        · have hxy : t • x + (1 - t) • y ∈ Ω :=
            hΩ_conv hx hy ht0.le (sub_nonneg.2 ht1.le) (add_sub_cancel t 1)
          simp only [g, hx, hy, hxy, TauCeti.erealIndicator_of_mem, add_zero]
          exact hf_eqcx.ineq (x := x) (y := y) ht0 ht1
        · have hgy : g y = ⊤ := by simp [g, hy, EReal.add_top_of_ne_bot (hf_proper.ne_bot y)]
          simp only [hgy, max_eq_right (le_top : g x ≤ ⊤), EReal.top_add_of_ne_bot herr_ne_bot,
            le_top]
      · have hgx : g x = ⊤ := by simp [g, hx, EReal.add_top_of_ne_bot (hf_proper.ne_bot x)]
        simp only [hgx, max_eq_left (le_top : g y ≤ ⊤), EReal.top_add_of_ne_bot herr_ne_bot,
          le_top]
  have hsuff_g : ∀ u : E, u ≠ 0 → e u 0 < qAsymptoticFun g u := by
    intro u hu
    by_contra hle; push Not at hle
    have hu_mem : u ∈ sublevelConeKq g e := mem_sublevelConeKq_iff.2 hle
    rw [hinter, mem_singleton_iff] at hu_mem
    exact hu hu_mem
  have hmin_g := exists_and_isCompact_argmin hg_proper hg_lsc hg_eqcx he_usc he_hom hsuff_g
  have hargmin_eq : argmin g = argminOn f Ω := by
    ext x₁
    simp only [mem_argmin_iff, mem_argminOn_iff, isGlobalMinOn_iff]
    constructor
    · intro hmin
      have hx₁_mem : x₁ ∈ Ω := by
        by_contra hnot
        have hle := hmin x₀
        simp [g, hnot, hx₀_mem, hx₀_top, EReal.add_top_of_ne_bot (hf_proper.ne_bot x₁)] at hle
      refine ⟨hx₁_mem, fun x hx ↦ ?_⟩
      simpa [g, hx₁_mem, hx] using hmin x
    · rintro ⟨hx₁_mem, hmin⟩ x
      by_cases hx : x ∈ Ω
      · simpa [g, hx₁_mem, hx] using hmin x hx
      · simp [g, hx₁_mem, hx, EReal.add_top_of_ne_bot (hf_proper.ne_bot x)]
  rwa [← hargmin_eq]

/-- Domain-coincident repair of **Proposition 14** (`\label{suff:constraint}`,
`AL-2026.tex:652-679`): when `{x | f x ≠ ⊤} = Ω` (which is automatically convex when `f` is
$e$-quasiconvex), if `(asymptoticCone ℝ Ω) ∩ sublevelConeKq f e = {0}`, then `argminOn f Ω` is
nonempty and compact. -/
theorem exists_and_isCompact_argminOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E}
    {f : E → EReal} {e : E → E → EReal}
    (hf_proper : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_eqcx : IsEQuasiconvex e f) (he_usc : UpperSemicontinuous (Function.uncurry e))
    (he_hom : ∀ (lam : ℝ) (x y : E), 0 ≤ lam → e (lam • x) (lam • y) = (lam : EReal) * e x y)
    (hdom : {x : E | f x ≠ ⊤} = Ω)
    (hinter : (asymptoticCone ℝ Ω) ∩ sublevelConeKq f e = {0}) :
    (argminOn f Ω).Nonempty ∧ IsCompact (argminOn f Ω) := by
  have hzero_cone : (0 : E) ∈ asymptoticCone ℝ Ω := by
    have h0 : (0 : E) ∈ (asymptoticCone ℝ Ω) ∩ sublevelConeKq f e := by
      rw [hinter]; exact mem_singleton 0
    exact h0.1
  have hΩ_ne : Ω.Nonempty := zero_mem_asymptoticCone.1 hzero_cone
  let g : E → EReal := fun x ↦ f x + TauCeti.erealIndicator Ω x
  have hg_eq : ∀ x : E, g x = f x := fun x ↦ by
    classical
    by_cases hx : x ∈ Ω
    · simp [g, hx]
    · have htop : f x = ⊤ := by
        by_contra hne; have : x ∈ {x : E | f x ≠ ⊤} := hne; rw [hdom] at this; exact hx this
      simp [g, hx, htop]
  have hargmin_eq : argmin g = argminOn f Ω := by
    ext x₀
    simp only [mem_argmin_iff, mem_argminOn_iff, isGlobalMinOn_iff, hg_eq]
    constructor
    · intro hmin
      have hx₀_mem : x₀ ∈ Ω := by
        by_contra hnot
        obtain ⟨x₁, hx₁⟩ := hΩ_ne
        have hx₁_top : f x₁ ≠ ⊤ := by have : x₁ ∈ Ω := hx₁; rw [← hdom] at this; exact this
        have htop : f x₀ = ⊤ := by
          by_contra hne; have : x₀ ∈ {x : E | f x ≠ ⊤} := hne; rw [hdom] at this; exact hnot this
        have hle := hmin x₁
        rw [htop, top_le_iff] at hle
        exact hx₁_top hle
      exact ⟨hx₀_mem, fun x _ ↦ hmin x⟩
    · rintro ⟨_, hmin⟩ x
      by_cases hx : x ∈ Ω
      · exact hmin x hx
      · have htop : f x = ⊤ := by
          by_contra hne; have : x ∈ {x : E | f x ≠ ⊤} := hne; rw [hdom] at this; exact hx this
        rw [htop]
        exact le_top
  have hdom_g : {x : E | g x ≠ ⊤} = Ω := by
    ext x; simp [hg_eq, ← hdom]
  have hmin_g := exists_and_isCompact_argmin_of_asymptoticCone
    (by simpa [funext hg_eq] using hf_proper)
    (by simpa [funext hg_eq] using hf_lsc)
    (by simpa [funext hg_eq] using hf_eqcx)
    he_usc he_hom fun u hu_cone hu ↦ by
      rw [hdom] at hu_cone
      by_contra hle; push Not at hle
      have hu_inter : u ∈ (asymptoticCone ℝ Ω) ∩ sublevelConeKq f e :=
        ⟨hu_cone, mem_sublevelConeKq_iff.2 hle⟩
      rw [hinter, mem_singleton_iff] at hu_inter
      exact hu hu_inter
  rw [funext hg_eq] at hargmin_eq
  rwa [hargmin_eq] at hmin_g

end ConstrainedExistence

end Papers.arxiv_2602_12455
