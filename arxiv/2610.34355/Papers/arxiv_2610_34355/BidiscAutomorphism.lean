module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, "Lempert left inverses of the
   Royal and Flat geodesics of the symmetrized bidisc", arXiv:2610.34355,
   https://arxiv.org/abs/2610.34355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34355.BidiscDefs

import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Symmetrized Bidisc Automorphisms and Flat-Geodesic Parameterization

Symmetrized bidisc automorphisms $T_a : \mathbb{G}_2 \simeq \mathbb{G}_2$ induced by unit-disc
Möbius factors $\phi_a$, invariance of affine complex hyperplane sections, and the unique
parameter $a \in \mathbb{D}$ satisfying $\beta = 2a / (1 + \lvert a \rvert^2)$ taking the flat
geodesic $f_\beta$ to $f_0 \circ \phi_{a^2}$. Formalizes the automorphism setup preceding
Proposition 3.6 in Section 3 of Naveen Gupta, *Lempert left inverses of the Royal and Flat
geodesics of the symmetrized bidisc* (`arXiv:2610.34355v1`).

## Main declarations

* `Papers.arxiv_2610_34355.symmetrizedBidiscAutDen_ne_zero`,
  `Papers.arxiv_2610_34355.symmetrizedBidiscAut`,
  `Papers.arxiv_2610_34355.isHolomorphicOnDomain_symmetrizedBidiscAut`,
  `Papers.arxiv_2610_34355.continuous_symmetrizedBidiscAut`: explicit formula, holomorphicity,
  and continuity of $T_a(z + w, zw) = (\phi_a(z) + \phi_a(w), \phi_a(z) \phi_a(w))$.
* `Papers.arxiv_2610_34355.exists_isComplexHyperplane_preimage_symmetrizedBidiscAut`: pullback of
  complex affine hyperplane intersections under $T_a$.
* `Papers.arxiv_2610_34355.flatGeodesicParam`,
  `Papers.arxiv_2610_34355.flatGeodesicParam_spec`,
  `Papers.arxiv_2610_34355.eq_flatGeodesicParam_iff`,
  `Papers.arxiv_2610_34355.existsUnique_two_mul_div_one_add_norm_sq_eq`,
  `Papers.arxiv_2610_34355.symmetrizedBidiscAut_flatGeodesic`: unique coupling
  $\beta = 2a / (1 + \lvert a \rvert^2)$ and geodesic identity
  $T_a(f_\beta(z)) = f_0(\phi_{a^2}(z))$.

## Source correspondence

* Section 3 (`arXiv:2610.34355v1`, lines 389–403): disc automorphisms $\phi_a$, symmetrized
  bidisc automorphism $T$, and the transformation $T(f_\beta(\lambda)) = f_0(\phi_{a^2}(\lambda))$.

## Formalization Notes

* In Section 3 (`arXiv:2610.34355v1`, lines 389–403), the parameter $a \in \mathbb{D}$ defining
  $T_a$ and $\phi_{a^2}$ is left implicitly coupled to $\beta \in \mathbb{D}$ via
  $\beta = 2a / (1 + \lvert a \rvert^2)$; `existsUnique_two_mul_div_one_add_norm_sq_eq` establishes
  existence and uniqueness of this coupling via `flatGeodesicParam β`.
-/

public section

namespace Papers.arxiv_2610_34355

open Complex Filter Function Metric Real Set Topology
open scoped Complex.UnitDisc

section AutomorphismAndParam

private lemma exists_symmetrization_eq (q : symmetrizedBidisc) :
    ∃ z w : 𝔻, (q : ℂ × ℂ) = ((z : ℂ) + (w : ℂ), (z : ℂ) * (w : ℂ)) := by
  rcases q with ⟨x, hx⟩
  rw [symmetrizedBidisc_def] at hx
  rcases hx with ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, h⟩
  exact ⟨.mk z₁ (mem_ball_zero_iff.mp hz₁), .mk z₂ (mem_ball_zero_iff.mp hz₂), by
    simpa [symmetrizationMap_apply] using h.symm⟩

/-- Nonvanishing of the automorphism denominator `1 - conj a * s + (conj a)^2 * p` on
`symmetrizedBidisc`. -/
theorem symmetrizedBidiscAutDen_ne_zero (a : 𝔻) (q : symmetrizedBidisc) :
    1 - starRingEnd ℂ (a : ℂ) * q.1.1 + starRingEnd ℂ (a : ℂ) ^ 2 * q.1.2 ≠ 0 := by
  obtain ⟨z, w, hzw⟩ := exists_symmetrization_eq q
  have h1 : q.1.1 = (z : ℂ) + (w : ℂ) := congrArg Prod.fst hzw
  have h2 : q.1.2 = (z : ℂ) * (w : ℂ) := congrArg Prod.snd hzw
  rw [h1, h2, show 1 - starRingEnd ℂ (a : ℂ) * ((z : ℂ) + (w : ℂ)) +
      starRingEnd ℂ (a : ℂ) ^ 2 * ((z : ℂ) * (w : ℂ)) =
      (1 - starRingEnd ℂ (a : ℂ) * (z : ℂ)) * (1 - starRingEnd ℂ (a : ℂ) * (w : ℂ)) by ring]
  exact mul_ne_zero (TauCeti.one_sub_conj_mul_ne_zero_unitDisc z a)
    (TauCeti.one_sub_conj_mul_ne_zero_unitDisc w a)

private lemma symmetrizedBidiscAut_formula_eq_symmetrization (a z w : 𝔻) :
    let s : ℂ := (z : ℂ) + (w : ℂ)
    let p : ℂ := (z : ℂ) * (w : ℂ)
    let den : ℂ := 1 - starRingEnd ℂ (a : ℂ) * s + starRingEnd ℂ (a : ℂ) ^ 2 * p
    (((1 + (‖(a : ℂ)‖ ^ 2 : ℂ)) * s - 2 * starRingEnd ℂ (a : ℂ) * p - 2 * (a : ℂ)) / den,
      (p - (a : ℂ) * s + (a : ℂ) ^ 2) / den) =
      ((TauCeti.unitDiscMoebius a z : ℂ) + (TauCeti.unitDiscMoebius a w : ℂ),
        (TauCeti.unitDiscMoebius a z : ℂ) * (TauCeti.unitDiscMoebius a w : ℂ)) := by
  have hz : 1 - starRingEnd ℂ (a : ℂ) * (z : ℂ) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_unitDisc z a
  have hw : 1 - starRingEnd ℂ (a : ℂ) * (w : ℂ) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_unitDisc w a
  have hden : 1 - starRingEnd ℂ (a : ℂ) * ((z : ℂ) + (w : ℂ)) +
      starRingEnd ℂ (a : ℂ) ^ 2 * ((z : ℂ) * (w : ℂ)) =
      (1 - starRingEnd ℂ (a : ℂ) * (z : ℂ)) * (1 - starRingEnd ℂ (a : ℂ) * (w : ℂ)) := by ring
  have hnorm : (‖(a : ℂ)‖ ^ 2 : ℂ) = starRingEnd ℂ (a : ℂ) * (a : ℂ) := by
    rw [← Complex.conj_mul']
  simp only [TauCeti.coe_unitDiscMoebius, Prod.mk.injEq, hden, hnorm]
  constructor <;> · field_simp [hz, hw]; ring

private lemma symmetrizedBidiscAut_mem_symmetrizedBidisc (a : 𝔻) (q : symmetrizedBidisc) :
    let den : ℂ := 1 - starRingEnd ℂ (a : ℂ) * q.1.1 + starRingEnd ℂ (a : ℂ) ^ 2 * q.1.2
    (((1 + (‖(a : ℂ)‖ ^ 2 : ℂ)) * q.1.1 - 2 * starRingEnd ℂ (a : ℂ) * q.1.2 - 2 * (a : ℂ)) / den,
      (q.1.2 - (a : ℂ) * q.1.1 + (a : ℂ) ^ 2) / den) ∈ symmetrizedBidisc := by
  obtain ⟨z, w, hzw⟩ := exists_symmetrization_eq q
  have h1 : q.1.1 = (z : ℂ) + (w : ℂ) := congrArg Prod.fst hzw
  have h2 : q.1.2 = (z : ℂ) * (w : ℂ) := congrArg Prod.snd hzw
  dsimp only
  rw [h1, h2, symmetrizedBidiscAut_formula_eq_symmetrization a z w]
  exact symmetrization_mem_symmetrizedBidisc _ _

private noncomputable def symmetrizedBidiscAutFun (a : 𝔻) (q : symmetrizedBidisc) :
    symmetrizedBidisc :=
  let den : ℂ := 1 - starRingEnd ℂ (a : ℂ) * q.1.1 + starRingEnd ℂ (a : ℂ) ^ 2 * q.1.2
  ⟨(((1 + (‖(a : ℂ)‖ ^ 2 : ℂ)) * q.1.1 - 2 * starRingEnd ℂ (a : ℂ) * q.1.2 - 2 * (a : ℂ)) / den,
    (q.1.2 - (a : ℂ) * q.1.1 + (a : ℂ) ^ 2) / den),
    symmetrizedBidiscAut_mem_symmetrizedBidisc a q⟩

private lemma symmetrizedBidiscAutFun_invol (a : 𝔻) (q : symmetrizedBidisc) :
    symmetrizedBidiscAutFun (-a) (symmetrizedBidiscAutFun a q) = q := by
  obtain ⟨z, w, hzw⟩ := exists_symmetrization_eq q
  have h1 : q.1.1 = (z : ℂ) + (w : ℂ) := congrArg Prod.fst hzw
  have h2 : q.1.2 = (z : ℂ) * (w : ℂ) := congrArg Prod.snd hzw
  have hstep1 : (symmetrizedBidiscAutFun a q : ℂ × ℂ) =
      ((TauCeti.unitDiscMoebius a z : ℂ) + (TauCeti.unitDiscMoebius a w : ℂ),
        (TauCeti.unitDiscMoebius a z : ℂ) * (TauCeti.unitDiscMoebius a w : ℂ)) := by
    change (_, _) = _
    rw [h1, h2, symmetrizedBidiscAut_formula_eq_symmetrization a z w]
  ext1
  change (_, _) = (q : ℂ × ℂ)
  rw [congrArg Prod.fst hstep1, congrArg Prod.snd hstep1,
    symmetrizedBidiscAut_formula_eq_symmetrization (-a)]
  have hz : TauCeti.unitDiscMoebius (-a) (TauCeti.unitDiscMoebius a z) = z :=
    congrFun (TauCeti.unitDiscMoebius_neg_comp_unitDiscMoebius a) z
  have hw : TauCeti.unitDiscMoebius (-a) (TauCeti.unitDiscMoebius a w) = w :=
    congrFun (TauCeti.unitDiscMoebius_neg_comp_unitDiscMoebius a) w
  rw [hz, hw, ← hzw]

/-- The automorphism $T_a : \mathbb{G}_2 \simeq \mathbb{G}_2$ induced by the unit-disc Möbius
factor $\phi_a$: $T_a(z + w, zw) = (\phi_a(z) + \phi_a(w), \phi_a(z)\phi_a(w))$. -/
noncomputable def symmetrizedBidiscAut (a : 𝔻) : symmetrizedBidisc ≃ symmetrizedBidisc where
  toFun := symmetrizedBidiscAutFun a
  invFun := symmetrizedBidiscAutFun (-a)
  left_inv q := symmetrizedBidiscAutFun_invol a q
  right_inv q := by simpa using symmetrizedBidiscAutFun_invol (-a) q

/-- Definitional unfolding of `symmetrizedBidiscAut`. -/
theorem symmetrizedBidiscAut_def (a : 𝔻) (q : symmetrizedBidisc) :
    (symmetrizedBidiscAut a q : ℂ × ℂ) =
      let den : ℂ := 1 - starRingEnd ℂ (a : ℂ) * q.1.1 + starRingEnd ℂ (a : ℂ) ^ 2 * q.1.2
      (((1 + (‖(a : ℂ)‖ ^ 2 : ℂ)) * q.1.1 - 2 * starRingEnd ℂ (a : ℂ) * q.1.2 - 2 * (a : ℂ)) /
          den,
        (q.1.2 - (a : ℂ) * q.1.1 + (a : ℂ) ^ 2) / den) := by rfl

@[simp, grind =] theorem coe_symmetrizedBidiscAut (a : 𝔻) (q : symmetrizedBidisc) :
    (symmetrizedBidiscAut a q : ℂ × ℂ) =
      (((1 + (‖(a : ℂ)‖ ^ 2 : ℂ)) * q.1.1 - 2 * starRingEnd ℂ (a : ℂ) * q.1.2 - 2 * (a : ℂ)) /
          (1 - starRingEnd ℂ (a : ℂ) * q.1.1 + starRingEnd ℂ (a : ℂ) ^ 2 * q.1.2),
        (q.1.2 - (a : ℂ) * q.1.1 + (a : ℂ) ^ 2) /
          (1 - starRingEnd ℂ (a : ℂ) * q.1.1 + starRingEnd ℂ (a : ℂ) ^ 2 * q.1.2)) := by rfl

@[simp] theorem symmetrizedBidiscAut_symmetrization (a z w : 𝔻) :
    symmetrizedBidiscAut a
        ⟨((z : ℂ) + (w : ℂ), (z : ℂ) * (w : ℂ)), symmetrization_mem_symmetrizedBidisc z w⟩ =
      ⟨((TauCeti.unitDiscMoebius a z : ℂ) + (TauCeti.unitDiscMoebius a w : ℂ),
          (TauCeti.unitDiscMoebius a z : ℂ) * (TauCeti.unitDiscMoebius a w : ℂ)),
        symmetrization_mem_symmetrizedBidisc _ _⟩ := by
  ext1
  rw [coe_symmetrizedBidiscAut]
  exact symmetrizedBidiscAut_formula_eq_symmetrization a z w

@[simp] theorem symmetrizedBidiscAut_symm (a : 𝔻) :
    (symmetrizedBidiscAut a).symm = symmetrizedBidiscAut (-a) :=
  Equiv.ext fun _ ↦ by rfl

/-- Holomorphicity of `symmetrizedBidiscAut a` on `symmetrizedBidisc`. -/
theorem isHolomorphicOnDomain_symmetrizedBidiscAut (a : 𝔻) :
    IsHolomorphicOnDomain (fun q : symmetrizedBidisc ↦ (symmetrizedBidiscAut a q : ℂ × ℂ)) := by
  rw [isHolomorphicOnDomain_iff]
  refine ⟨fun x : ℂ × ℂ ↦
      (((1 + (‖(a : ℂ)‖ ^ 2 : ℂ)) * x.1 - 2 * starRingEnd ℂ (a : ℂ) * x.2 - 2 * (a : ℂ)) /
          (1 - starRingEnd ℂ (a : ℂ) * x.1 + starRingEnd ℂ (a : ℂ) ^ 2 * x.2),
        (x.2 - (a : ℂ) * x.1 + (a : ℂ) ^ 2) /
          (1 - starRingEnd ℂ (a : ℂ) * x.1 + starRingEnd ℂ (a : ℂ) ^ 2 * x.2)),
    ?_, fun q ↦ (coe_symmetrizedBidiscAut a q).symm⟩
  have hden : DifferentiableOn ℂ
      (fun x : ℂ × ℂ ↦ 1 - starRingEnd ℂ (a : ℂ) * x.1 + starRingEnd ℂ (a : ℂ) ^ 2 * x.2)
      symmetrizedBidisc :=
    (by fun_prop : Differentiable ℂ _).differentiableOn
  have hnum1 : DifferentiableOn ℂ (fun x : ℂ × ℂ ↦
      (1 + (‖(a : ℂ)‖ ^ 2 : ℂ)) * x.1 - 2 * starRingEnd ℂ (a : ℂ) * x.2 - 2 * (a : ℂ))
      symmetrizedBidisc :=
    (by fun_prop : Differentiable ℂ _).differentiableOn
  have hnum2 : DifferentiableOn ℂ (fun x : ℂ × ℂ ↦ x.2 - (a : ℂ) * x.1 + (a : ℂ) ^ 2)
      symmetrizedBidisc :=
    (by fun_prop : Differentiable ℂ _).differentiableOn
  have hne : ∀ x ∈ symmetrizedBidisc,
      1 - starRingEnd ℂ (a : ℂ) * x.1 + starRingEnd ℂ (a : ℂ) ^ 2 * x.2 ≠ 0 :=
    fun x hx ↦ symmetrizedBidiscAutDen_ne_zero a ⟨x, hx⟩
  simp_rw [div_eq_mul_inv]
  exact (hnum1.mul (hden.inv hne)).prodMk (hnum2.mul (hden.inv hne))

/-- Continuity of `symmetrizedBidiscAut a` on `symmetrizedBidisc`. -/
theorem continuous_symmetrizedBidiscAut (a : 𝔻) : Continuous (symmetrizedBidiscAut a) :=
  Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    (isHolomorphicOnDomain_symmetrizedBidiscAut a).continuous

/-- Pulling back a complex affine hyperplane meeting the range of `symmetrizedBidiscAut a` on
`symmetrizedBidisc` yields a complex affine hyperplane with identical intersection with
`symmetrizedBidisc`. -/
theorem exists_isComplexHyperplane_preimage_symmetrizedBidiscAut (a : 𝔻)
    {H : Set (ℂ × ℂ)} (hH : IsComplexHyperplane H)
    (hne : ∃ q : symmetrizedBidisc, (symmetrizedBidiscAut a q : ℂ × ℂ) ∈ H) :
    ∃ H' : Set (ℂ × ℂ), IsComplexHyperplane H' ∧
      ∀ q : symmetrizedBidisc, (symmetrizedBidiscAut a q : ℂ × ℂ) ∈ H ↔ (q : ℂ × ℂ) ∈ H' := by
  rw [isComplexHyperplane_iff] at hH
  rcases hH with ⟨L, k, hL_ne, rfl⟩
  let α : ℂ := L (1, 0)
  let β : ℂ := L (0, 1)
  have hL_eq : ∀ x : ℂ × ℂ, L x = α * x.1 + β * x.2 := fun x ↦ by
    have hx : x = x.1 • ((1 : ℂ), (0 : ℂ)) + x.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm x.1 α, mul_comm x.2 β]
  let α' : ℂ := α * (1 + (‖(a : ℂ)‖ ^ 2 : ℂ)) - β * (a : ℂ) + k * starRingEnd ℂ (a : ℂ)
  let β' : ℂ := -2 * α * starRingEnd ℂ (a : ℂ) + β - k * starRingEnd ℂ (a : ℂ) ^ 2
  let k' : ℂ := 2 * α * (a : ℂ) - β * (a : ℂ) ^ 2 + k
  let L' : ℂ × ℂ →ₗ[ℂ] ℂ := α' • LinearMap.fst ℂ ℂ ℂ + β' • LinearMap.snd ℂ ℂ ℂ
  have hiff : ∀ q : symmetrizedBidisc,
      L (symmetrizedBidiscAut a q : ℂ × ℂ) = k ↔ L' (q : ℂ × ℂ) = k' := fun q ↦ by
    have hden : 1 - starRingEnd ℂ (a : ℂ) * q.1.1 + starRingEnd ℂ (a : ℂ) ^ 2 * q.1.2 ≠ 0 :=
      symmetrizedBidiscAutDen_ne_zero a q
    rw [hL_eq, coe_symmetrizedBidiscAut]
    simp only [L', LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    simp_rw [mul_div_assoc', ← add_div]
    rw [div_eq_iff hden]
    constructor <;> intro h <;> linear_combination h
  have hL'_ne : L' ≠ 0 := fun h0 ↦ by
    rcases hne with ⟨q₀, hq₀⟩
    have hk' : k' = 0 := by
      have hq₀' := (hiff q₀).mp hq₀
      rw [h0, LinearMap.zero_apply] at hq₀'
      exact hq₀'.symm
    have hL_all : ∀ r : symmetrizedBidisc, L (r : ℂ × ℂ) = k := fun r ↦ by
      obtain ⟨q, hq⟩ := (symmetrizedBidiscAut a).surjective r
      rw [← hq, hiff q, h0, LinearMap.zero_apply, hk']
    have hr0 : ((0 : ℂ), (0 : ℂ)) ∈ symmetrizedBidisc := by
      rw [mem_symmetrizedBidisc_iff]; norm_num
    have hr1 : ((1 / 2 : ℂ), (0 : ℂ)) ∈ symmetrizedBidisc := by
      rw [mem_symmetrizedBidisc_iff]; norm_num
    have hr2 : ((0 : ℂ), (1 / 2 : ℂ)) ∈ symmetrizedBidisc := by
      rw [mem_symmetrizedBidisc_iff]; norm_num
    have hk0 : k = 0 := by simpa [hL_eq] using (hL_all ⟨(0, 0), hr0⟩).symm
    have hα0 : α = 0 := by
      have := hL_all ⟨(1 / 2, 0), hr1⟩
      rw [hL_eq, hk0] at this; simpa using this
    have hβ0 : β = 0 := by
      have := hL_all ⟨(0, 1 / 2), hr2⟩
      rw [hL_eq, hk0] at this; simpa using this
    exact hL_ne (LinearMap.ext fun x ↦ by simp [hL_eq x, hα0, hβ0])
  exact ⟨{x : ℂ × ℂ | L' x = k'}, isComplexHyperplane_iff.mpr ⟨L', k', hL'_ne, rfl⟩, hiff⟩

/-- Canonical parameter $a \in \mathbb{D}$ associated to $\beta \in \mathbb{D}$ via
$\beta = 2a / (1 + |a|^2)$, explicitly given by
$a = \beta / (1 + \sqrt{1 - |\beta|^2})$. -/
noncomputable def flatGeodesicParam (β : 𝔻) : 𝔻 :=
  UnitDisc.mk ((β : ℂ) / ((1 + Real.sqrt (1 - ‖(β : ℂ)‖ ^ 2) : ℝ) : ℂ)) (by
    have hden_ge : (1 : ℝ) ≤ 1 + Real.sqrt (1 - ‖(β : ℂ)‖ ^ 2) := by
      linarith [Real.sqrt_nonneg (1 - ‖(β : ℂ)‖ ^ 2)]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hden_ge),
      div_lt_one (zero_lt_one.trans_le hden_ge)]
    exact β.norm_lt_one.trans_le hden_ge)

/-- Definitional unfolding of `flatGeodesicParam`. -/
theorem flatGeodesicParam_def (β : 𝔻) :
    flatGeodesicParam β =
      UnitDisc.mk ((β : ℂ) / ((1 + Real.sqrt (1 - ‖(β : ℂ)‖ ^ 2) : ℝ) : ℂ)) (by
        have hden_ge : (1 : ℝ) ≤ 1 + Real.sqrt (1 - ‖(β : ℂ)‖ ^ 2) := by
          linarith [Real.sqrt_nonneg (1 - ‖(β : ℂ)‖ ^ 2)]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hden_ge),
          div_lt_one (zero_lt_one.trans_le hden_ge)]
        exact β.norm_lt_one.trans_le hden_ge) := by rfl

@[simp, grind =] theorem coe_flatGeodesicParam (β : 𝔻) :
    (flatGeodesicParam β : ℂ) =
      (β : ℂ) / ((1 + Real.sqrt (1 - ‖(β : ℂ)‖ ^ 2) : ℝ) : ℂ) := by rfl

/-- The canonical parameter `flatGeodesicParam β` satisfies `β = 2a / (1 + ‖a‖^2)`. -/
theorem flatGeodesicParam_spec (β : 𝔻) :
    (β : ℂ) = 2 * (flatGeodesicParam β : ℂ) / (1 + ‖(flatGeodesicParam β : ℂ)‖ ^ 2) := by
  set s : ℝ := Real.sqrt (1 - ‖(β : ℂ)‖ ^ 2)
  have hs_sq : s ^ 2 = 1 - ‖(β : ℂ)‖ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr β.sq_norm_lt_one.le)
  have h1s_pos : 0 < 1 + s := by linarith [Real.sqrt_nonneg (1 - ‖(β : ℂ)‖ ^ 2)]
  have h1s_c : ((1 + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1s_pos.ne'
  have hnorm_a : ‖(flatGeodesicParam β : ℂ)‖ ^ 2 = (1 - s) / (1 + s) := by
    rw [coe_flatGeodesicParam, norm_div, Complex.norm_real, Real.norm_of_nonneg h1s_pos.le,
      div_pow, show ‖(β : ℂ)‖ ^ 2 = 1 - s ^ 2 by linarith]
    field_simp [h1s_pos.ne']; ring
  have hid_r : 1 + ‖(flatGeodesicParam β : ℂ)‖ ^ 2 = 2 / (1 + s) := by
    rw [hnorm_a]; field_simp [h1s_pos.ne']; ring
  have hden_eq : (1 : ℂ) + (‖(flatGeodesicParam β : ℂ)‖ ^ 2 : ℂ) = 2 / ((1 + s : ℝ) : ℂ) := by
    exact_mod_cast hid_r
  have hs_def : Real.sqrt (1 - ‖(β : ℂ)‖ ^ 2) = s := rfl
  rw [hden_eq, coe_flatGeodesicParam, hs_def]
  field_simp [h1s_c]

/-- Equivalence `a = flatGeodesicParam β ↔ (β : ℂ) = 2 * a / (1 + ‖a‖^2)` for `β, a : 𝔻`. -/
theorem eq_flatGeodesicParam_iff (β a : 𝔻) :
    a = flatGeodesicParam β ↔ (β : ℂ) = 2 * (a : ℂ) / (1 + ‖(a : ℂ)‖ ^ 2) := by
  constructor
  · rintro rfl; exact flatGeodesicParam_spec β
  · intro hβ
    have h1a : 0 < 1 + ‖(a : ℂ)‖ ^ 2 := by positivity
    have hnorm_β : ‖(β : ℂ)‖ = 2 * ‖(a : ℂ)‖ / (1 + ‖(a : ℂ)‖ ^ 2) := by
      rw [hβ, norm_div, norm_mul, Complex.norm_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_pow,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg h1a.le]
    have h1sub : 1 - ‖(β : ℂ)‖ ^ 2 = ((1 - ‖(a : ℂ)‖ ^ 2) / (1 + ‖(a : ℂ)‖ ^ 2)) ^ 2 := by
      rw [hnorm_β]; field_simp [h1a.ne']; ring
    have hs_val : Real.sqrt (1 - ‖(β : ℂ)‖ ^ 2) =
        (1 - ‖(a : ℂ)‖ ^ 2) / (1 + ‖(a : ℂ)‖ ^ 2) := by
      rw [h1sub, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr a.sq_norm_lt_one.le) h1a.le)]
    have h1s_val : 1 + Real.sqrt (1 - ‖(β : ℂ)‖ ^ 2) = 2 / (1 + ‖(a : ℂ)‖ ^ 2) := by
      rw [hs_val]; field_simp [h1a.ne']; ring
    ext
    rw [coe_flatGeodesicParam, h1s_val, hβ]
    push_cast
    have h1ac : (1 : ℂ) + (‖(a : ℂ)‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast h1a.ne'
    field_simp [h1ac]

/-- Uniqueness and existence of `a : 𝔻` satisfying `(β : ℂ) = 2 * a / (1 + ‖a‖^2)`. -/
theorem existsUnique_two_mul_div_one_add_norm_sq_eq (β : 𝔻) :
    ∃! a : 𝔻, (β : ℂ) = 2 * (a : ℂ) / (1 + ‖(a : ℂ)‖ ^ 2) :=
  ⟨flatGeodesicParam β, flatGeodesicParam_spec β,
    fun a ha ↦ (eq_flatGeodesicParam_iff β a).mpr ha⟩

/-- Action of the automorphism $T_a$ on the flat geodesic $f_\beta$ when
$\beta = 2a / (1 + |a|^2)$: $T_a(f_\beta(z)) = f_0(\phi_{a^2}(z))$. -/
theorem symmetrizedBidiscAut_flatGeodesic {β a : 𝔻}
    (hβ : (β : ℂ) = 2 * (a : ℂ) / (1 + ‖(a : ℂ)‖ ^ 2)) (z : 𝔻) :
    symmetrizedBidiscAut a (flatGeodesic β z) =
      flatGeodesicZero (TauCeti.unitDiscMoebiusEquiv (a * a) z) := by
  ext1
  rw [coe_symmetrizedBidiscAut, coe_flatGeodesicZero, coe_flatGeodesic]
  have h1a_r : (1 : ℝ) + ‖(a : ℂ)‖ ^ 2 ≠ 0 := by positivity
  have h1a : (1 : ℂ) + (‖(a : ℂ)‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast h1a_r
  have hnorm : (‖(a : ℂ)‖ ^ 2 : ℂ) = (a : ℂ) * starRingEnd ℂ (a : ℂ) := by
    rw [← Complex.mul_conj']
  have hβ_conj : starRingEnd ℂ (β : ℂ) =
      2 * starRingEnd ℂ (a : ℂ) / (1 + (‖(a : ℂ)‖ ^ 2 : ℂ)) := by
    rw [hβ, map_div₀, map_mul, map_ofNat, map_add, map_one, map_pow, Complex.conj_ofReal]
  have hden_prod : 1 - starRingEnd ℂ (a : ℂ) * ((β : ℂ) + starRingEnd ℂ (β : ℂ) * (z : ℂ)) +
      starRingEnd ℂ (a : ℂ) ^ 2 * (z : ℂ) ≠ 0 := by
    simpa [coe_flatGeodesic] using symmetrizedBidiscAutDen_ne_zero a (flatGeodesic β z)
  have hden_moeb : 1 - starRingEnd ℂ ((a * a : 𝔻) : ℂ) * (z : ℂ) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_unitDisc z (a * a)
  rw [TauCeti.unitDiscMoebiusEquiv_apply, TauCeti.coe_unitDiscMoebius]
  simp only [UnitDisc.coe_mul, map_mul] at hden_moeb ⊢
  rw [Prod.mk.injEq]
  constructor
  · have hnum0 : (1 + (‖(a : ℂ)‖ ^ 2 : ℂ)) * ((β : ℂ) + starRingEnd ℂ (β : ℂ) * (z : ℂ)) -
        2 * starRingEnd ℂ (a : ℂ) * (z : ℂ) - 2 * (a : ℂ) = 0 := by
      rw [hβ_conj, hβ]; field_simp [h1a]; ring
    rw [hnum0, zero_div]
  · rw [div_eq_div_iff hden_prod hden_moeb, hβ_conj, hβ]
    rw [hnorm] at h1a ⊢
    field_simp [h1a]; ring

end AutomorphismAndParam

end Papers.arxiv_2610_34355
