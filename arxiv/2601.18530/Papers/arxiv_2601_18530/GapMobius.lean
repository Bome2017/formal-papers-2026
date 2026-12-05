module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliasghar Sarizadeh, "Equicontinuity of the
   Hutchinson operator $F$ and sensitivity of $F_-$", arXiv:2601.18530,
   https://arxiv.org/abs/2601.18530. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18530.CantorIFS
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import PaperLib.Topology.Instances.AddCircle
import PaperLib.Dynamics.Circle.OrderCocycle

/-!
# Gap Möbius Circle Homeomorphisms and Full Symmetric Cantor IFS (`arXiv:2601.18530`)

Constructs the gap-transitive circle homeomorphisms `gapMobiusHomeo r hr` fixing $[1/4, 3/4]$
pointwise (hence leaving `cantorCircleSet` pointwise fixed) and acting on the principal Cantor
gap $G_0 = (3/4, 5/4)$ by Möbius conjugation with scaling $r > 0$.

Combined with `plA` and `plB` from `CantorIFS.lean`, this yields:
- `fullCantorSymmIFS`: the 8-generator symmetric IFS
  $\mathcal{F}_0 = \{a, a^{-1}, b, b^{-1}, c_2, c_2^{-1}, c_3, c_3^{-1}\}$ preserving $K$, acting
  minimally on $K$, and having dense orbits in $S^1$ for every point of $S^1 \setminus K$
  (realizing the hypotheses of Section 2, lines 169–174 of `arXiv:2601.18530`);
- `fullTheoremA_IFS`: the 9-generator IFS $\mathcal{F} = \mathcal{F}_0 \cup \{h\}$ with
  $K \subsetneq h(K)$ and attracting fixed point $7/8 \in S^1 \setminus K$;
- `fullCantorSymmIFS_orbit_dense_of_not_mem`: every $x \in S^1 \setminus K$ has dense
  $\mathcal{F}_0$-orbit in $S^1$ (and even-length $\mathcal{F}_0$-orbit from $0$).
-/

public section

namespace Papers.arxiv_2601_18530

open TopologicalSpace Metric Filter Dynamics

noncomputable section

section GapMobiusHomeomorphism

private def gapMobiusUnitReal (r : ℝ) (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then u
  else 1 / 2 + 1 / 2 * ((r * (2 * u - 1)) / (1 - (2 * u - 1) + r * (2 * u - 1)))

private lemma gapMobiusUnitReal_of_le {r u : ℝ} (hu : u ≤ 1 / 2) :
    gapMobiusUnitReal r u = u := by
  unfold gapMobiusUnitReal; split_ifs <;> rfl

private lemma gapMobiusUnitReal_of_gt {r u : ℝ} (hu : 1 / 2 < u) :
    gapMobiusUnitReal r u =
      1 / 2 + 1 / 2 * ((r * (2 * u - 1)) / (1 - (2 * u - 1) + r * (2 * u - 1))) := by
  unfold gapMobiusUnitReal; split_ifs <;> linarith

private lemma gapMobiusUnitReal_denom_pos {r u : ℝ} (hr : 0 < r) (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 1) :
    0 < 1 - (2 * u - 1) + r * (2 * u - 1) := by
  rcases eq_or_lt_of_le hu1 with rfl | hgt
  · linarith
  · have hs_pos : 0 < 2 * u - 1 := by linarith
    have h1s_nonneg : 0 ≤ 1 - (2 * u - 1) := by linarith
    have hrs_pos : 0 < r * (2 * u - 1) := mul_pos hr hs_pos
    linarith

private lemma gapMobiusUnitReal_mem_unitInterval {r : ℝ} (hr : 0 < r) (u : unitInterval) :
    gapMobiusUnitReal r u ∈ unitInterval := by
  rcases le_or_gt (u : ℝ) (1 / 2) with hle | hgt
  · rw [gapMobiusUnitReal_of_le hle, Set.mem_Icc]
    exact ⟨u.2.1, le_trans hle (by norm_num)⟩
  · rw [gapMobiusUnitReal_of_gt hgt, Set.mem_Icc]
    have hd : 0 < 1 - (2 * (u : ℝ) - 1) + r * (2 * (u : ℝ) - 1) :=
      gapMobiusUnitReal_denom_pos hr hgt.le u.2.2
    have hnum_nonneg : 0 ≤ r * (2 * (u : ℝ) - 1) := by
      have : 0 ≤ 2 * (u : ℝ) - 1 := by linarith
      positivity
    have hfrac_nonneg : 0 ≤ (r * (2 * (u : ℝ) - 1)) /
        (1 - (2 * (u : ℝ) - 1) + r * (2 * (u : ℝ) - 1)) := div_nonneg hnum_nonneg hd.le
    have hfrac_le : (r * (2 * (u : ℝ) - 1)) /
        (1 - (2 * (u : ℝ) - 1) + r * (2 * (u : ℝ) - 1)) ≤ 1 := by
      rw [div_le_one hd]
      linarith [u.2.2]
    constructor <;> linarith

private def gapMobiusUnit (r : ℝ) (hr : 0 < r) (u : unitInterval) : unitInterval :=
  ⟨gapMobiusUnitReal r u, gapMobiusUnitReal_mem_unitInterval hr u⟩

private lemma continuous_gapMobiusUnit {r : ℝ} (hr : 0 < r) :
    Continuous (gapMobiusUnit r hr) := by
  rw [continuous_induced_rng]
  let s1 : Set unitInterval := {u | (u : ℝ) ≤ 1 / 2}
  let s2 : Set unitInterval := {u | 1 / 2 ≤ (u : ℝ)}
  have hs1 : IsClosed s1 := isClosed_le continuous_subtype_val continuous_const
  have hs2 : IsClosed s2 := isClosed_le continuous_const continuous_subtype_val
  have heq : (fun u : unitInterval ↦ (gapMobiusUnit r hr u : ℝ)) =
      Set.piecewise s1 (fun u : unitInterval ↦ (u : ℝ))
        (fun u : unitInterval ↦
          1 / 2 + 1 / 2 * ((r * (2 * (u : ℝ) - 1)) /
            (1 - (2 * (u : ℝ) - 1) + r * (2 * (u : ℝ) - 1)))) := by
    ext u
    by_cases hu : u ∈ s1
    · rw [Set.piecewise_eq_of_mem _ _ _ hu]
      exact gapMobiusUnitReal_of_le hu
    · rw [Set.piecewise_eq_of_notMem _ _ _ hu]
      have hgt : 1 / 2 < (u : ℝ) := lt_of_not_ge hu
      exact gapMobiusUnitReal_of_gt hgt
  have hcont : Continuous (fun u : unitInterval ↦ (gapMobiusUnit r hr u : ℝ)) := by
    have hcont2 : Continuous (fun u : unitInterval ↦
        1 / 2 + 1 / 2 * ((r * (2 * (u : ℝ) - 1)) /
          (1 - max 0 (2 * (u : ℝ) - 1) + r * max 0 (2 * (u : ℝ) - 1)))) := by
      refine continuous_const.add (continuous_const.mul (Continuous.div ?_ ?_ ?_))
      · fun_prop
      · fun_prop
      · intro u
        have hm0 : 0 ≤ max (0 : ℝ) (2 * (u : ℝ) - 1) := le_max_left _ _
        have hm1 : max (0 : ℝ) (2 * (u : ℝ) - 1) ≤ 1 :=
          max_le zero_le_one (by linarith [u.2.2])
        rcases eq_or_lt_of_le hm0 with h0 | hpos
        · rw [← h0]; simp
        · have hrm : 0 < r * max (0 : ℝ) (2 * (u : ℝ) - 1) := mul_pos hr hpos
          linarith
    have heq2 : (fun u : unitInterval ↦ (gapMobiusUnit r hr u : ℝ)) =
        Set.piecewise s1 (fun u : unitInterval ↦ (u : ℝ))
          (fun u : unitInterval ↦
            1 / 2 + 1 / 2 * ((r * (2 * (u : ℝ) - 1)) /
              (1 - max 0 (2 * (u : ℝ) - 1) + r * max 0 (2 * (u : ℝ) - 1)))) := by
      ext u
      by_cases hu : u ∈ s1
      · rw [Set.piecewise_eq_of_mem _ _ _ hu]
        exact gapMobiusUnitReal_of_le hu
      · rw [Set.piecewise_eq_of_notMem _ _ _ hu]
        have hgt : 1 / 2 < (u : ℝ) := lt_of_not_ge hu
        have hu2 : 0 ≤ 2 * (u : ℝ) - 1 := by linarith
        change gapMobiusUnitReal r u = _
        rw [gapMobiusUnitReal_of_gt hgt, max_eq_right hu2]
    rw [heq2]
    refine Continuous.piecewise ?_ continuous_subtype_val hcont2
    intro u hu
    rw [frontier_eq_closure_inter_closure] at hu
    have hv1 : (u : ℝ) ≤ 1 / 2 := hs1.closure_subset hu.1
    have hv2 : 1 / 2 ≤ (u : ℝ) := by
      have hcl : closure s1ᶜ ⊆ s2 := hs2.closure_subset_iff.mpr fun x hx ↦ by
        change 1 / 2 ≤ (x : ℝ); exact le_of_not_ge hx
      exact hcl hu.2
    have hhalf : (u : ℝ) = 1 / 2 := le_antisymm hv1 hv2
    simp [hhalf]
  exact hcont

private lemma gapMobiusUnit_zero {r : ℝ} (hr : 0 < r) : gapMobiusUnit r hr 0 = 0 := by
  ext; exact gapMobiusUnitReal_of_le (by norm_num)

private lemma gapMobiusUnit_one {r : ℝ} (hr : 0 < r) : gapMobiusUnit r hr 1 = 1 := by
  ext
  change gapMobiusUnitReal r 1 = 1
  rw [gapMobiusUnitReal_of_gt (by norm_num : (1 / 2 : ℝ) < 1)]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne]
  ring

private lemma gapMobiusUnit_inv {r : ℝ} (hr : 0 < r) (u : unitInterval) :
    gapMobiusUnit r⁻¹ (inv_pos.mpr hr) (gapMobiusUnit r hr u) = u := by
  ext
  rcases le_or_gt (u : ℝ) (1 / 2) with hle | hgt
  · have h1 : (gapMobiusUnit r hr u : ℝ) = u := gapMobiusUnitReal_of_le hle
    change gapMobiusUnitReal r⁻¹ (gapMobiusUnit r hr u : ℝ) = u
    rw [h1, gapMobiusUnitReal_of_le hle]
  · have h1 : (gapMobiusUnit r hr u : ℝ) =
        1 / 2 + 1 / 2 * ((r * (2 * (u : ℝ) - 1)) /
          (1 - (2 * (u : ℝ) - 1) + r * (2 * (u : ℝ) - 1))) :=
      gapMobiusUnitReal_of_gt hgt
    have hd : 0 < 1 - (2 * (u : ℝ) - 1) + r * (2 * (u : ℝ) - 1) :=
      gapMobiusUnitReal_denom_pos hr hgt.le u.2.2
    have hgt' : 1 / 2 < (gapMobiusUnit r hr u : ℝ) := by
      rw [h1]
      have hpos : 0 < (r * (2 * (u : ℝ) - 1)) /
          (1 - (2 * (u : ℝ) - 1) + r * (2 * (u : ℝ) - 1)) :=
        div_pos (mul_pos hr (by linarith)) hd
      linarith
    change gapMobiusUnitReal r⁻¹ (gapMobiusUnit r hr u : ℝ) = u
    rw [gapMobiusUnitReal_of_gt hgt', h1]
    set s : ℝ := 2 * (u : ℝ) - 1
    set x : ℝ := (r * s) / (1 - s + r * s)
    have h2 : 2 * (1 / 2 + 1 / 2 * x) - 1 = x := by ring
    rw [h2]
    have hx_eq : (r⁻¹ * x) / (1 - x + r⁻¹ * x) = s := by
      dsimp [x]
      have hd_ne : 1 - s + r * s ≠ 0 := hd.ne'
      have hr_ne : r ≠ 0 := hr.ne'
      have hd2_ne : 1 - (r * s) / (1 - s + r * s) + r⁻¹ * ((r * s) / (1 - s + r * s)) ≠ 0 := by
        have hs_pos : 0 < s := by dsimp [s]; linarith
        have hs_le : s ≤ 1 := by dsimp [s]; linarith [u.2.2]
        have hx_pos : 0 < (r * s) / (1 - s + r * s) := div_pos (mul_pos hr hs_pos) hd
        have hx_le : (r * s) / (1 - s + r * s) ≤ 1 := by rw [div_le_one hd]; linarith
        have : 0 < r⁻¹ * ((r * s) / (1 - s + r * s)) := mul_pos (inv_pos.mpr hr) hx_pos
        linarith
      rw [div_eq_iff hd2_ne]
      field_simp [hd_ne, hr_ne]
      ring
    rw [hx_eq]
    dsimp [s]
    ring

private def gapMobiusLoopMap {r : ℝ} (hr : 0 < r) : C(UnitAddCircle, UnitAddCircle) :=
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  (AddCircle.continuousMapEquivLoop (1 : ℝ) UnitAddCircle).symm
    ⟨⟨fun u ↦ ((gapMobiusUnit r hr u : ℝ) : UnitAddCircle),
      continuous_quotient_mk'.comp (continuous_subtype_val.comp (continuous_gapMobiusUnit hr))⟩,
     by
       dsimp only [ContinuousMap.coe_mk]
       rw [gapMobiusUnit_zero hr, gapMobiusUnit_one hr]
       have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
       have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
       rw [h0, h1, AddCircle.coe_zero, AddCircle.coe_period 1]⟩

private lemma gapMobiusLoopMap_coe {r : ℝ} (hr : 0 < r) (u : unitInterval) :
    gapMobiusLoopMap hr ((u : ℝ) : UnitAddCircle) =
      ((gapMobiusUnit r hr u : ℝ) : UnitAddCircle) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h := AddCircle.continuousMapEquivLoop_symm_coe_mul_period (1 : ℝ)
    (f := ⟨⟨fun u ↦ ((gapMobiusUnit r hr u : ℝ) : UnitAddCircle),
      continuous_quotient_mk'.comp (continuous_subtype_val.comp (continuous_gapMobiusUnit hr))⟩,
     by
       dsimp only [ContinuousMap.coe_mk]
       rw [gapMobiusUnit_zero hr, gapMobiusUnit_one hr]
       have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
       have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
       rw [h0, h1, AddCircle.coe_zero, AddCircle.coe_period 1]⟩) u
  simpa [gapMobiusLoopMap] using h

private def gapMobiusLoopHomeo {r : ℝ} (hr : 0 < r) : UnitAddCircle ≃ₜ UnitAddCircle where
  toFun := gapMobiusLoopMap hr
  invFun := gapMobiusLoopMap (inv_pos.mpr hr)
  left_inv z := by
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    set u0 := AddCircle.equivIco (1 : ℝ) 0 z
    have hu_mem : (u0 : ℝ) ∈ unitInterval := ⟨u0.2.1, le_of_lt (by simpa using u0.2.2)⟩
    let u : unitInterval := ⟨u0, hu_mem⟩
    have hz : ((u : ℝ) : UnitAddCircle) = z := AddCircle.coe_equivIco
    rw [← hz, gapMobiusLoopMap_coe, gapMobiusLoopMap_coe, gapMobiusUnit_inv]
  right_inv z := by
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    set u0 := AddCircle.equivIco (1 : ℝ) 0 z
    have hu_mem : (u0 : ℝ) ∈ unitInterval := ⟨u0.2.1, le_of_lt (by simpa using u0.2.2)⟩
    let u : unitInterval := ⟨u0, hu_mem⟩
    have hz : ((u : ℝ) : UnitAddCircle) = z := AddCircle.coe_equivIco
    have hinv2 : (r⁻¹)⁻¹ = r := inv_inv r
    rw [← hz, gapMobiusLoopMap_coe, gapMobiusLoopMap_coe]
    have h := gapMobiusUnit_inv (inv_pos.mpr hr) u
    simpa [hinv2] using congrArg (fun v : unitInterval ↦ ((v : ℝ) : UnitAddCircle)) h
  continuous_toFun := (gapMobiusLoopMap hr).continuous
  continuous_invFun := (gapMobiusLoopMap (inv_pos.mpr hr)).continuous

/-- Circle homeomorphism fixing $[1/4, 3/4]$ pointwise and acting on the principal Cantor gap
$G_0 = (3/4, 5/4)$ by Möbius conjugation with scaling $r > 0$. -/
def gapMobiusHomeo {r : ℝ} (hr : 0 < r) : UnitAddCircle ≃ₜ UnitAddCircle :=
  (Homeomorph.addRight (-((1 / 4 : ℝ) : UnitAddCircle))).trans
    ((gapMobiusLoopHomeo hr).trans (Homeomorph.addRight ((1 / 4 : ℝ) : UnitAddCircle)))

lemma gapMobiusHomeo_symm {r : ℝ} (hr : 0 < r) :
    (gapMobiusHomeo hr).symm = gapMobiusHomeo (inv_pos.mpr hr) := by
  ext z
  simp only [gapMobiusHomeo, Homeomorph.trans_apply, Homeomorph.symm_trans_apply,
    Homeomorph.addRight_symm, neg_neg]
  rfl

lemma gapMobiusHomeo_coe_of_mem_Icc {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 3 / 4) :
    gapMobiusHomeo hr (t : UnitAddCircle) = (t : UnitAddCircle) := by
  have hsub : (Homeomorph.addRight (-((1 / 4 : ℝ) : UnitAddCircle))) (t : UnitAddCircle) =
      ((t - 1 / 4 : ℝ) : UnitAddCircle) := by
    change (t : UnitAddCircle) + -((1 / 4 : ℝ) : UnitAddCircle) = _
    rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg]
  let u : unitInterval := ⟨t - 1 / 4, ⟨by linarith, by linarith⟩⟩
  have hloop : gapMobiusLoopHomeo hr ((u : ℝ) : UnitAddCircle) = ((u : ℝ) : UnitAddCircle) := by
    change gapMobiusLoopMap hr ((u : ℝ) : UnitAddCircle) = _
    rw [gapMobiusLoopMap_coe]
    have hle : (u : ℝ) ≤ 1 / 2 := by dsimp [u]; linarith
    have hfix : (gapMobiusUnit r hr u : ℝ) = u := gapMobiusUnitReal_of_le hle
    rw [hfix]
  calc gapMobiusHomeo hr (t : UnitAddCircle)
      = (Homeomorph.addRight ((1 / 4 : ℝ) : UnitAddCircle))
          (gapMobiusLoopHomeo hr ((Homeomorph.addRight (-((1 / 4 : ℝ) : UnitAddCircle)))
            (t : UnitAddCircle))) := rfl
    _ = ((u : ℝ) : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle) := by
          rw [hsub]
          exact congrArg (· + ((1 / 4 : ℝ) : UnitAddCircle)) hloop
    _ = (t : UnitAddCircle) := by
          dsimp [u]; exact sub_add_cancel _ _

lemma gapMobiusHomeo_image_cantorCircleSet {r : ℝ} (hr : 0 < r) :
    gapMobiusHomeo hr '' cantorCircleSet = cantorCircleSet := by
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, hmem, rfl⟩
    rw [mem_cantorCircleSet_iff_exists_real] at hmem ⊢
    obtain ⟨t, ht, rfl⟩ := hmem
    obtain ⟨ht1, ht2⟩ := cantorRealSet_subset_Icc ht
    rw [gapMobiusHomeo_coe_of_mem_Icc hr ht1 ht2]
    exact ⟨t, ht, rfl⟩
  · intro hz
    rw [mem_cantorCircleSet_iff_exists_real] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    obtain ⟨ht1, ht2⟩ := cantorRealSet_subset_Icc ht
    exact ⟨(t : UnitAddCircle),
      (mem_cantorCircleSet_iff_exists_real (t : UnitAddCircle)).mpr ⟨t, ht, rfl⟩,
      gapMobiusHomeo_coe_of_mem_Icc hr ht1 ht2⟩

/-- Parametrization $s \in (0, 1) \mapsto (3/4 + s / 2 : \mathbb{R}) \in S^1$ of the principal
Cantor gap $G_0 = (3/4, 5/4)$. -/
@[expose] def gapParam (s : ℝ) : UnitAddCircle := ((3 / 4 + s / 2 : ℝ) : UnitAddCircle)

lemma gapParam_def (s : ℝ) : gapParam s = ((3 / 4 + s / 2 : ℝ) : UnitAddCircle) := rfl

lemma gapMobiusHomeo_gapParam {r : ℝ} (hr : 0 < r) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    gapMobiusHomeo hr (gapParam s) = gapParam ((r * s) / (1 - s + r * s)) := by
  have hsub : (Homeomorph.addRight (-((1 / 4 : ℝ) : UnitAddCircle))) (gapParam s) =
      ((1 / 2 + s / 2 : ℝ) : UnitAddCircle) := by
    change ((3 / 4 + s / 2 : ℝ) : UnitAddCircle) + -((1 / 4 : ℝ) : UnitAddCircle) = _
    rw [← AddCircle.coe_neg, ← AddCircle.coe_add]
    congr 1; ring
  let u : unitInterval := ⟨1 / 2 + s / 2, ⟨by linarith, by linarith⟩⟩
  have hgt : (1 / 2 : ℝ) < (u : ℝ) := by dsimp [u]; linarith
  have hval : (gapMobiusUnit r hr u : ℝ) =
      1 / 2 + 1 / 2 * ((r * (2 * (u : ℝ) - 1)) /
        (1 - (2 * (u : ℝ) - 1) + r * (2 * (u : ℝ) - 1))) :=
    gapMobiusUnitReal_of_gt hgt
  have hloop_u : gapMobiusLoopHomeo hr ((u : ℝ) : UnitAddCircle) =
      ((gapMobiusUnit r hr u : ℝ) : UnitAddCircle) := gapMobiusLoopMap_coe hr u
  calc gapMobiusHomeo hr (gapParam s)
      = (Homeomorph.addRight ((1 / 4 : ℝ) : UnitAddCircle))
          (gapMobiusLoopHomeo hr ((Homeomorph.addRight (-((1 / 4 : ℝ) : UnitAddCircle)))
            (gapParam s))) := rfl
    _ = ((gapMobiusUnit r hr u : ℝ) : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle) := by
          rw [hsub]
          exact congrArg (· + ((1 / 4 : ℝ) : UnitAddCircle)) hloop_u
    _ = gapParam ((r * s) / (1 - s + r * s)) := by
          rw [hval, ← AddCircle.coe_add]
          unfold gapParam
          congr 1
          have hu2 : 2 * (u : ℝ) - 1 = s := by dsimp [u]; ring
          rw [hu2]; ring

lemma gapMobiusHomeo_iter_gapParam {r : ℝ} (hr : 0 < r) (n : ℕ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    (gapMobiusHomeo hr)^[n] (gapParam s) = gapParam ((r ^ n * s) / (1 - s + r ^ n * s)) := by
  induction n with
  | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, one_mul]
      congr 1; field_simp; ring
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hd : 0 < 1 - s + r ^ n * s := by
        have : 0 < r ^ n * s := mul_pos (pow_pos hr n) hs0
        linarith
      have hsn0 : 0 < (r ^ n * s) / (1 - s + r ^ n * s) :=
        div_pos (mul_pos (pow_pos hr n) hs0) hd
      have hsn1 : (r ^ n * s) / (1 - s + r ^ n * s) < 1 := by
        rw [div_lt_one hd]; linarith
      rw [gapMobiusHomeo_gapParam hr hsn0 hsn1]
      congr 1
      have hd_ne : 1 - s + r ^ n * s ≠ 0 := hd.ne'
      have hd2_ne : 1 - s + r ^ (n + 1) * s ≠ 0 := by
        have : 0 < 1 - s + r ^ (n + 1) * s := by
          have : 0 < r ^ (n + 1) * s := mul_pos (pow_pos hr (n + 1)) hs0
          linarith
        exact this.ne'
      have hd3_ne : 1 - (r ^ n * s) / (1 - s + r ^ n * s) +
          r * ((r ^ n * s) / (1 - s + r ^ n * s)) ≠ 0 := by
        have : 0 < r * ((r ^ n * s) / (1 - s + r ^ n * s)) := mul_pos hr hsn0
        linarith
      rw [div_eq_div_iff hd3_ne hd2_ne, pow_succ']
      field_simp [hd_ne]
      ring

end GapMobiusHomeomorphism

section FullCantorSymmIFS

/-- Scaling-2 gap Möbius circle homeomorphism $c_2$. -/
def plC2 : UnitAddCircle ≃ₜ UnitAddCircle := gapMobiusHomeo (by norm_num : (0 : ℝ) < 2)

/-- Scaling-3 gap Möbius circle homeomorphism $c_3$. -/
def plC3 : UnitAddCircle ≃ₜ UnitAddCircle := gapMobiusHomeo (by norm_num : (0 : ℝ) < 3)

/-- Full 8-generator symmetric IFS
$\mathcal{F}_0 = \{a, a^{-1}, b, b^{-1}, c_2, c_2^{-1}, c_3, c_3^{-1}\}$ preserving $K$ and acting
transitively on $S^1 \setminus K$. -/
@[expose] def fullCantorSymmIFS : Fin 8 → UnitAddCircle ≃ₜ UnitAddCircle
  | ⟨0, _⟩ => plA
  | ⟨1, _⟩ => plA.symm
  | ⟨2, _⟩ => plB
  | ⟨3, _⟩ => plB.symm
  | ⟨4, _⟩ => plC2
  | ⟨5, _⟩ => plC2.symm
  | ⟨6, _⟩ => plC3
  | ⟨7, _⟩ => plC3.symm

lemma fullCantorSymmIFS_0 : fullCantorSymmIFS 0 = plA := rfl
lemma fullCantorSymmIFS_1 : fullCantorSymmIFS 1 = plA.symm := rfl
lemma fullCantorSymmIFS_2 : fullCantorSymmIFS 2 = plB := rfl
lemma fullCantorSymmIFS_3 : fullCantorSymmIFS 3 = plB.symm := rfl
lemma fullCantorSymmIFS_4 : fullCantorSymmIFS 4 = plC2 := rfl
lemma fullCantorSymmIFS_5 : fullCantorSymmIFS 5 = plC2.symm := rfl
lemma fullCantorSymmIFS_6 : fullCantorSymmIFS 6 = plC3 := rfl
lemma fullCantorSymmIFS_7 : fullCantorSymmIFS 7 = plC3.symm := rfl

/-- Full 9-generator circle IFS
$\mathcal{F} = \{a, a^{-1}, b, b^{-1}, c_2, c_2^{-1}, c_3, c_3^{-1}, h\}$ for Theorem A. -/
@[expose] def fullTheoremA_IFS : Fin 9 → UnitAddCircle ≃ₜ UnitAddCircle
  | ⟨0, _⟩ => plA
  | ⟨1, _⟩ => plA.symm
  | ⟨2, _⟩ => plB
  | ⟨3, _⟩ => plB.symm
  | ⟨4, _⟩ => plC2
  | ⟨5, _⟩ => plC2.symm
  | ⟨6, _⟩ => plC3
  | ⟨7, _⟩ => plC3.symm
  | ⟨8, _⟩ => plH

lemma fullTheoremA_IFS_0 : fullTheoremA_IFS 0 = plA := rfl
lemma fullTheoremA_IFS_1 : fullTheoremA_IFS 1 = plA.symm := rfl
lemma fullTheoremA_IFS_2 : fullTheoremA_IFS 2 = plB := rfl
lemma fullTheoremA_IFS_3 : fullTheoremA_IFS 3 = plB.symm := rfl
lemma fullTheoremA_IFS_4 : fullTheoremA_IFS 4 = plC2 := rfl
lemma fullTheoremA_IFS_5 : fullTheoremA_IFS 5 = plC2.symm := rfl
lemma fullTheoremA_IFS_6 : fullTheoremA_IFS 6 = plC3 := rfl
lemma fullTheoremA_IFS_7 : fullTheoremA_IFS 7 = plC3.symm := rfl
lemma fullTheoremA_IFS_8 : fullTheoremA_IFS 8 = plH := rfl

lemma fullCantorSymmIFS_isSymmetric : IsSymmetricIFS fullCantorSymmIFS := by
  intro i
  fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨0, by simp [fullCantorSymmIFS]⟩
  · exact ⟨3, rfl⟩
  · exact ⟨2, by simp [fullCantorSymmIFS]⟩
  · exact ⟨5, rfl⟩
  · exact ⟨4, by simp [fullCantorSymmIFS]⟩
  · exact ⟨7, rfl⟩
  · exact ⟨6, by simp [fullCantorSymmIFS]⟩

lemma invIFS_fullTheoremA_image_cantorCircleSet_subset (i : Fin 9) :
    (invIFS fullTheoremA_IFS i) '' cantorCircleSet ⊆ cantorCircleSet := by
  fin_cases i
  · simp [fullTheoremA_IFS, plA_symm_image_cantorCircleSet]
  · simp [fullTheoremA_IFS, plA_image_cantorCircleSet]
  · simp [fullTheoremA_IFS, plB_symm_image_cantorCircleSet]
  · simp [fullTheoremA_IFS, plB_image_cantorCircleSet]
  · simp [fullTheoremA_IFS, plC2, gapMobiusHomeo_symm, gapMobiusHomeo_image_cantorCircleSet]
  · simp [fullTheoremA_IFS, plC2, gapMobiusHomeo_image_cantorCircleSet]
  · simp [fullTheoremA_IFS, plC3, gapMobiusHomeo_symm, gapMobiusHomeo_image_cantorCircleSet]
  · simp [fullTheoremA_IFS, plC3, gapMobiusHomeo_image_cantorCircleSet]
  · simp only [invIFS_apply, fullTheoremA_IFS]
    exact plH_symm_image_cantorCircleSet_ssubset.1

lemma invWordMap_fullTheoremA_mem_cantorCircleSet (ω : ℕ → Fin 9) (n : ℕ) {z : UnitAddCircle}
    (hz : z ∈ cantorCircleSet) :
    wordMap (invIFS fullTheoremA_IFS) ω n z ∈ cantorCircleSet := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
      rw [wordMap_succ]
      exact invIFS_fullTheoremA_image_cantorCircleSet_subset (ω n) ⟨_, ih, rfl⟩

private lemma addOrderOf_log2_div_log3_eq_zero :
    addOrderOf (((Real.log 2 / Real.log 3 : ℝ) : UnitAddCircle)) = 0 := by
  rw [addOrderOf_eq_zero_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨k, hk_pos_nat, hzero⟩
  have hk : k ≠ 0 := hk_pos_nat.ne'
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hcoe : (((k : ℝ) * (Real.log 2 / Real.log 3) : ℝ) : UnitAddCircle) = 0 := by
    simpa [nsmul_eq_mul] using hzero
  rw [AddCircle.coe_eq_zero_iff] at hcoe
  obtain ⟨z, hz⟩ := hcoe
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
  have hmul : (z : ℝ) * Real.log 3 = (k : ℝ) * Real.log 2 := by
    have h1 : (z : ℝ) * 1 = (k : ℝ) * (Real.log 2 / Real.log 3) := by simpa [zsmul_eq_mul] using hz
    field_simp [hlog3_pos.ne'] at h1
    linarith
  have hz_pos : 0 < z := by
    have : (0 : ℝ) < z := by nlinarith
    exact_mod_cast this
  have hnat : (3 : ℕ) ^ z.toNat = 2 ^ k := by
    have hz_eq : (z : ℝ) = (z.toNat : ℝ) := by
      have : (0 : ℤ) ≤ z := le_of_lt hz_pos
      exact_mod_cast (Int.toNat_of_nonneg this).symm
    have hmul' : (z.toNat : ℝ) * Real.log 3 = (k : ℝ) * Real.log 2 := by
      rw [← hz_eq]; exact hmul
    have hexp := congrArg Real.exp hmul'
    rw [Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    norm_cast at hexp
  have heven : Even ((2 : ℕ) ^ k) := (even_two).pow_of_ne_zero hk
  rw [← hnat] at heven
  have hodd : Odd ((3 : ℕ) ^ z.toNat) := Odd.pow (by decide : Odd (3 : ℕ))
  exact (Nat.not_even_iff_odd.mpr hodd) heven

lemma gapMobius_dense_in_gap {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    {I : Set UnitAddCircle} (hIopen : IsOpen I)
    (hIne : (I ∩ (gapParam '' Set.Ioo (0 : ℝ) 1)).Nonempty) :
    ∃ (n : ℕ) (ω : ℕ → Fin 8),
      wordMap fullCantorSymmIFS ω n (gapParam s₀) ∈ I := by
  rcases hIne with ⟨y, hyI, ⟨s₁, ⟨hs₁0, hs₁1⟩, rfl⟩⟩
  have hcont_gapParam : Continuous gapParam := by
    unfold gapParam
    exact continuous_quotient_mk'.comp (by fun_prop)
  obtain ⟨δ₁, hδ₁, hball⟩ :=
    Metric.mem_nhds_iff.mp ((hIopen.preimage hcont_gapParam).mem_nhds hyI)
  let δ : ℝ := min δ₁ (min (s₁ / 2) ((1 - s₁) / 2))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min (by linarith) (by linarith))
  let v₀ : ℝ := s₀ / (1 - s₀)
  let v₁ : ℝ := s₁ / (1 - s₁)
  have hv₀ : 0 < v₀ := div_pos hs₀0 (by linarith)
  have hv₁ : 0 < v₁ := div_pos hs₁0 (by linarith)
  have hcont_inv : ContinuousAt (fun v : ℝ ↦ v / (1 + v)) v₁ := by
    have hd : 1 + v₁ ≠ 0 := by linarith
    fun_prop (disch := assumption)
  obtain ⟨η₁, hη₁, hη₁_map⟩ := Metric.continuousAt_iff.mp hcont_inv δ hδ
  let η : ℝ := min η₁ (v₁ / 2)
  have hη : 0 < η := lt_min hη₁ (by linarith)
  let w₁ : ℝ := Real.log (v₁ / v₀)
  have hcont_exp : ContinuousAt (fun w : ℝ ↦ Real.exp w * v₀) w₁ := by fun_prop
  obtain ⟨γ, hγ, hγ_map⟩ := Metric.continuousAt_iff.mp hcont_exp η hη
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let α : ℝ := Real.log 2 / Real.log 3
  have hdense := (AddCircle.denseRange_add_nsmul_iff_addOrderOf_eq_zero.mpr
    addOrderOf_log2_div_log3_eq_zero) (0 : UnitAddCircle)
  let U : Set UnitAddCircle :=
    {z : UnitAddCircle | dist z (((w₁ / Real.log 3 : ℝ) : UnitAddCircle)) < γ / Real.log 3}
  have hU_open : IsOpen U :=
    isOpen_lt (Continuous.dist continuous_id continuous_const) continuous_const
  have hU_mem : (((w₁ / Real.log 3 : ℝ) : UnitAddCircle)) ∈ U := by
    simp [U, div_pos hγ hlog3_pos]
  obtain ⟨_, hm, ⟨m, rfl⟩⟩ :=
    mem_closure_iff_nhds.mp (hdense (((w₁ / Real.log 3 : ℝ) : UnitAddCircle))) U
      (hU_open.mem_nhds hU_mem)
  change dist ((0 : UnitAddCircle) + m • (((Real.log 2 / Real.log 3 : ℝ) : UnitAddCircle)))
    (((w₁ / Real.log 3 : ℝ) : UnitAddCircle)) < γ / Real.log 3 at hm
  rw [zero_add, ← AddCircle.coe_nsmul, nsmul_eq_mul] at hm
  obtain ⟨k, hk⟩ := UnitAddCircle.exists_int_dist_coe_eq_abs_sub
    ((m : ℝ) * α) (w₁ / Real.log 3)
  rw [hk] at hm
  have hw_close : |(m : ℝ) * Real.log 2 + (-k : ℤ) * Real.log 3 - w₁| < γ := by
    have hmul := mul_lt_mul_of_pos_right hm hlog3_pos
    rw [div_mul_cancel₀ _ hlog3_pos.ne'] at hmul
    have halg : ((m : ℝ) * α - w₁ / Real.log 3 - (k : ℝ)) * Real.log 3 =
        (m : ℝ) * Real.log 2 + (-k : ℤ) * Real.log 3 - w₁ := by
      dsimp [α]
      push_cast
      field_simp [hlog3_pos.ne']
      ring
    have habs : |((m : ℝ) * α - w₁ / Real.log 3 - (k : ℝ)) * Real.log 3| =
        |(m : ℝ) * α - w₁ / Real.log 3 - (k : ℝ)| * Real.log 3 := by
      rw [abs_mul, abs_of_pos hlog3_pos]
    rw [halg] at habs
    linarith
  let w : ℝ := (m : ℝ) * Real.log 2 + (-k : ℤ) * Real.log 3
  have hv_close : |Real.exp w * v₀ - v₁| < η := by
    have hdist := hγ_map hw_close
    rw [Real.dist_eq, Real.exp_log (div_pos hv₁ hv₀), div_mul_cancel₀ _ hv₀.ne'] at hdist
    exact hdist
  have hv_pos : 0 < Real.exp w * v₀ := mul_pos (Real.exp_pos w) hv₀
  have hs_close : |(Real.exp w * v₀) / (1 + Real.exp w * v₀) - s₁| < δ := by
    have hv1_eq : v₁ / (1 + v₁) = s₁ := by
      dsimp [v₁]
      have h1 : 1 - s₁ ≠ 0 := by linarith
      field_simp [h1]
      ring
    have hv_dist : dist (Real.exp w * v₀) v₁ < η₁ :=
      lt_of_lt_of_le (by rwa [Real.dist_eq]) (min_le_left _ _)
    have hdist := hη₁_map hv_dist
    rwa [Real.dist_eq, hv1_eq] at hdist
  have hexp_eq : Real.exp w * v₀ = ((2 : ℝ) ^ m * (3 : ℝ) ^ (-k : ℤ) * s₀) / (1 - s₀) := by
    have hw_exp : Real.exp w = (2 : ℝ) ^ m * (3 : ℝ) ^ (-k : ℤ) := by
      dsimp [w]
      have hexp3 : Real.exp ((-k : ℤ) * Real.log 3) = (3 : ℝ) ^ (-k : ℤ) := by
        rcases le_or_gt (0 : ℤ) (-k) with hnonneg | hneg
        · lift (-k) to ℕ using hnonneg with n₃
          rw [Int.cast_natCast, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
            zpow_natCast]
        · have hpos : (0 : ℤ) < k := by omega
          lift k to ℕ using hpos.le with n₃
          rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.exp_neg, Real.exp_nat_mul,
            Real.exp_log (by norm_num : (0 : ℝ) < 3), zpow_neg, zpow_natCast]
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), hexp3]
    rw [hw_exp]
    dsimp [v₀]
    ring
  have hs_eq : (Real.exp w * v₀) / (1 + Real.exp w * v₀) =
      ((2 : ℝ) ^ m * (3 : ℝ) ^ (-k : ℤ) * s₀) /
        (1 - s₀ + (2 : ℝ) ^ m * (3 : ℝ) ^ (-k : ℤ) * s₀) := by
    rw [hexp_eq]
    have h1 : 1 - s₀ ≠ 0 := by linarith
    field_simp [h1]
  have htarget_in_I :
      gapParam (((2 : ℝ) ^ m * (3 : ℝ) ^ (-k : ℤ) * s₀) /
        (1 - s₀ + (2 : ℝ) ^ m * (3 : ℝ) ^ (-k : ℤ) * s₀)) ∈ I := by
    change ((2 : ℝ) ^ m * (3 : ℝ) ^ (-k : ℤ) * s₀) /
        (1 - s₀ + (2 : ℝ) ^ m * (3 : ℝ) ^ (-k : ℤ) * s₀) ∈ gapParam ⁻¹' I
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, ← hs_eq]
    exact lt_of_lt_of_le hs_close (min_le_left _ _)
  -- Realize `gapParam (((2^m * 3^(-k)) * s₀) / ...)` by `plC2^[m]` after `plC3` / `plC3.symm`
  have hstep3 : ∃ (n₃ : ℕ) (ω₃ : ℕ → Fin 8),
      wordMap fullCantorSymmIFS ω₃ n₃ (gapParam s₀) =
        gapParam (((3 : ℝ) ^ (-k : ℤ) * s₀) / (1 - s₀ + (3 : ℝ) ^ (-k : ℤ) * s₀)) := by
    rcases le_or_gt (0 : ℤ) (-k) with hnonneg | hneg
    · lift (-k) to ℕ using hnonneg with n₃
      refine ⟨n₃, fun _ ↦ 6, ?_⟩
      have hconst : ∀ j : ℕ, wordMap fullCantorSymmIFS (fun _ ↦ (6 : Fin 8)) j (gapParam s₀) =
          plC3^[j] (gapParam s₀) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj => rw [wordMap_succ, Function.iterate_succ_apply', ihj]; rfl
      rw [hconst n₃, plC3, gapMobiusHomeo_iter_gapParam (by norm_num) n₃ hs₀0 hs₀1]
      simp [zpow_natCast]
    · have hpos : (0 : ℤ) < k := by omega
      lift k to ℕ using hpos.le with n₃
      refine ⟨n₃, fun _ ↦ 7, ?_⟩
      have hconst : ∀ j : ℕ, wordMap fullCantorSymmIFS (fun _ ↦ (7 : Fin 8)) j (gapParam s₀) =
          (plC3.symm)^[j] (gapParam s₀) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj => rw [wordMap_succ, Function.iterate_succ_apply', ihj]; rfl
      rw [hconst n₃, plC3, gapMobiusHomeo_symm,
        gapMobiusHomeo_iter_gapParam (by norm_num) n₃ hs₀0 hs₀1]
      have hzpow : ((3 : ℝ)⁻¹) ^ n₃ = (3 : ℝ) ^ (-(n₃ : ℤ)) := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [hzpow]
  rcases hstep3 with ⟨n₃, ω₃, hω₃⟩
  let s' : ℝ := ((3 : ℝ) ^ (-k : ℤ) * s₀) / (1 - s₀ + (3 : ℝ) ^ (-k : ℤ) * s₀)
  have hd' : 0 < 1 - s₀ + (3 : ℝ) ^ (-k : ℤ) * s₀ := by
    have : 0 < (3 : ℝ) ^ (-k : ℤ) * s₀ := mul_pos (zpow_pos (by norm_num) _) hs₀0
    linarith
  have hs'0 : 0 < s' := div_pos (mul_pos (zpow_pos (by norm_num) _) hs₀0) hd'
  have hs'1 : s' < 1 := by
    dsimp [s']; rw [div_lt_one hd']; linarith
  refine ⟨n₃ + m, fun j ↦ if j < n₃ then ω₃ j else 4, ?_⟩
  have hconcat : ∀ (r : ℕ),
      wordMap fullCantorSymmIFS (fun j ↦ if j < n₃ then ω₃ j else 4) (n₃ + r) (gapParam s₀) =
        plC2^[r] (wordMap fullCantorSymmIFS ω₃ n₃ (gapParam s₀)) := by
    intro r
    induction r with
    | zero =>
        simp only [Nat.add_zero, Function.iterate_zero_apply]
        have hcongr : ∀ (t : ℕ) (u v : ℕ → Fin 8),
            (∀ j < t, u j = v j) → wordMap fullCantorSymmIFS u t (gapParam s₀) =
              wordMap fullCantorSymmIFS v t (gapParam s₀) := by
          intro t u v huv
          induction t with
          | zero => rfl
          | succ t iht =>
              simp only [wordMap_succ]
              rw [huv t (Nat.lt_succ_self t), iht (fun j hj ↦ huv j (Nat.lt_succ_of_lt hj))]
        exact hcongr n₃ _ _ fun j hj ↦ by simp [hj]
    | succ r ihr =>
        rw [← Nat.add_assoc, wordMap_succ, Function.iterate_succ_apply', ihr]
        have hlt : ¬ n₃ + r < n₃ := by omega
        simp [hlt, fullCantorSymmIFS]
  rw [hconcat m, hω₃, plC2, gapMobiusHomeo_iter_gapParam (by norm_num) m hs'0 hs'1]
  have halg2 : ((2 : ℝ) ^ m * s') / (1 - s' + (2 : ℝ) ^ m * s') =
      ((2 : ℝ) ^ m * (3 : ℝ) ^ (-k : ℤ) * s₀) /
        (1 - s₀ + (2 : ℝ) ^ m * (3 : ℝ) ^ (-k : ℤ) * s₀) := by
    dsimp [s']
    have hd'_ne : 1 - s₀ + (3 : ℝ) ^ (-k : ℤ) * s₀ ≠ 0 := hd'.ne'
    have hden1 : 1 - (3 : ℝ) ^ (-k : ℤ) * s₀ / (1 - s₀ + (3 : ℝ) ^ (-k : ℤ) * s₀) +
        (2 : ℝ) ^ m * ((3 : ℝ) ^ (-k : ℤ) * s₀ / (1 - s₀ + (3 : ℝ) ^ (-k : ℤ) * s₀)) ≠ 0 := by
      have : 0 < (2 : ℝ) ^ m * s' := mul_pos (pow_pos (by norm_num) m) hs'0
      dsimp [s'] at this; linarith [hs'1]
    have hden2 : 1 - s₀ + (2 : ℝ) ^ m * (3 : ℝ) ^ (-k : ℤ) * s₀ ≠ 0 := by
      have : 0 < (2 : ℝ) ^ m * (3 : ℝ) ^ (-k : ℤ) * s₀ :=
        mul_pos (mul_pos (pow_pos (by norm_num) m) (zpow_pos (by norm_num) _)) hs₀0
      linarith
    rw [div_eq_div_iff hden1 hden2]
    field_simp [hd'_ne]
    ring
  rw [halg2]
  exact htarget_in_I

end FullCantorSymmIFS

end

end Papers.arxiv_2601_18530
