module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy M. Dover, "Nests and nest
   accessories", arXiv:2610.05514, https://arxiv.org/abs/2610.05514. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05514.QMinusOneReplaceability

/-!
# Section 6 (Part IV): Companion Disjoint Replaceable $(q - 1)$-Nests (Theorem 6.4)

Formalization of **Theorem 6.4** (existence of a companion disjoint Bruck-replaceable
$(q - 1)$-nest $\hat{N} = \hat{D}^H$ for any purely secant $(q - 1)$-nest $N = D^H$ relative
to the $\{0, \infty\}$-bundle $B$, $q$ odd) from:
- **Title**: Nests and nest accessories
- **Authors**: Jeremy M. Dover
- **arXiv**: `arXiv:2610.05514`
- **License**: CC BY 4.0 (<http://creativecommons.org/licenses/by/4.0/>)

## Main results

* `Papers.arxiv_2610_05514.exists_disjoint_replaceable_companion`: **Theorem 6.4**, proving that
  for any circle $D$ purely secant to $B$ whose $H$-orbit forms a $(q - 1)$-nest $N$, there
  exists a purely secant circle $\hat{D}$ whose $H$-orbit $\hat{N}$ is a Bruck-replaceable
  $(q - 1)$-nest such that every circle in $N$ is disjoint from every circle in $\hat{N}$.
-/

@[expose] public section

open scoped OnePoint MatrixGroups

namespace Papers.arxiv_2610_05514

section CompanionNests

variable {K : Type*} [Field K]

private lemma circleEquiv_set_eq' {σ : K ≃+* K}
    (g : (CircleGeometry.miquelianPlane σ).autSubgroup)
    (C : CircleGeometry.MiquelianCircle σ) :
    (g.1.circleEquiv C).1 = g.1.pointEquiv '' C.1 := by
  ext z
  simp only [Set.mem_image]
  refine ⟨fun hz ↦ ⟨g.1.pointEquiv.symm z, ?_, g.1.pointEquiv.apply_symm_apply z⟩, ?_⟩
  · have h := g.2.mem_circleSet_iff (g.1.pointEquiv.symm z) C
    rw [g.1.pointEquiv.apply_symm_apply] at h
    exact h.mp hz
  · rintro ⟨w, hw, rfl⟩
    exact (g.2.mem_circleSet_iff w C).mpr hw

private lemma autSubgroup_ext_pointEquiv {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    {g₁ g₂ : (CircleGeometry.miquelianPlane σ).autSubgroup}
    (hpt : ∀ z : OnePoint K, g₁.1.pointEquiv z = g₂.1.pointEquiv z) :
    g₁ = g₂ := by
  apply Subtype.ext
  apply CircleGeometry.Aut.ext (Equiv.ext hpt) _ (Equiv.ext fun k ↦ Fin.elim0 k)
  refine Equiv.ext fun c ↦ ?_
  apply (CircleGeometry.isMobiusPlane_miquelianPlane hσ).1.circleSet_injective
  change (g₁.1.circleEquiv c).1 = (g₂.1.circleEquiv c).1
  rw [circleEquiv_set_eq' g₁ c, circleEquiv_set_eq' g₂ c]
  ext z
  simp only [Set.mem_image, hpt]

/-- **Theorem 6.4** (Section 6): let $D$ be a purely secant circle to the $\{0, \infty\}$-bundle
$B$ ($q$ odd) whose $H$-orbit forms a $(q - 1)$-nest $N$. Then there exists a purely secant
circle $\hat{D}$ to $B$ whose $H$-orbit $\hat{N}$ also forms a Bruck-replaceable $(q - 1)$-nest
such that every circle in $N$ is disjoint from every circle in $\hat{N}$. -/
theorem exists_disjoint_replaceable_companion [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (hodd : ringChar (CircleGeometry.miquelianSubfield σ) ≠ 2)
    {β : Kˣ} (hβ : IsPrimitiveRoot β (Nat.card K - 1))
    {D : CircleGeometry.MiquelianCircle σ} (hD : IsPurelySecantToBundle σ D)
    (hNest : IsTNest σ (bundleOrbit σ β D) (Nat.card (CircleGeometry.miquelianSubfield σ) - 1)) :
    ∃ Dhat : CircleGeometry.MiquelianCircle σ,
      IsPurelySecantToBundle σ Dhat ∧
      IsTNest σ (bundleOrbit σ β Dhat) (Nat.card (CircleGeometry.miquelianSubfield σ) - 1) ∧
      IsBruckReplaceableNest σ (bundleOrbit σ β Dhat) ∧
      ∀ C ∈ bundleOrbit σ β D, ∀ C' ∈ bundleOrbit σ β Dhat, Disjoint C.1 C'.1 := by
  classical
  let F := CircleGeometry.miquelianSubfield σ
  let q := Nat.card F
  have _ : Finite F := Subtype.finite
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype K := Fintype.ofFinite K
  have hq_odd : Odd q := by
    rw [show q = Fintype.card F from Nat.card_eq_fintype_card]
    exact Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hodd)
  have hq2 : 2 ≤ q := hσ.two_le_natCard_miquelianSubfield
  have hq_pos : 0 < q := by omega
  have hq1_le : 1 ≤ q := Nat.one_le_of_lt hq_pos
  have hq1_pos : 0 < q - 1 := by omega
  have hq2_ge1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq_pos
  have htwoF : (2 : F) ≠ 0 := Ring.two_ne_zero hodd
  have htwoK : (2 : K) ≠ 0 := fun h ↦ htwoF (Subtype.ext h)
  have hcardK : Nat.card K = q ^ 2 := hσ.natCard_eq_sq
  have hordβ : orderOf β = q ^ 2 - 1 := by rw [← hβ.eq_orderOf, hcardK]
  obtain ⟨dU, b, hd, s₀, hs₀0, hs₀, hγD_eq⟩ :=
    (bundleOrbit_isTNest_iff hσ hodd hβ hD).mp hNest
  have hb0 : b ≠ 0 := fun h0 ↦ hs₀0 (eq_zero_of_pow_eq_zero (by rw [← hs₀, h0, zero_mul]))
  have hb1_ne0 : b + 1 ≠ 0 := fun h0 ↦ hs₀0 (eq_zero_of_pow_eq_zero (by rw [← hs₀, h0, mul_zero]))
  have hb0K : (b : K) ≠ 0 := fun h ↦ hb0 (Subtype.ext h)
  let γ := CircleGeometry.pglAut σ (CircleGeometry.affPGL dU 0)
  let D₀ := orrCircle hσ hd
  -- Step 1: Set `ε = β ^ ((q + 1) / 2)`, so `σ ε = -ε` and `ε ^ 2 = β ^ (q + 1)` is a
  -- nonsquare in `F`.
  let m₁ := (q + 1) / 2
  have hm₁2 : 2 * m₁ = q + 1 := Nat.two_mul_div_two_of_even (hq_odd.add_one)
  let N_half := (q ^ 2 - 1) / 2
  have hN_half_mul : 2 * N_half = q ^ 2 - 1 :=
    Nat.two_mul_div_two_of_even (by
      have hfact : q ^ 2 - 1 = (q + 1) * (q - 1) := by zify [hq2_ge1, hq1_le]; ring
      rw [hfact]; exact (hq_odd.add_one).mul_right _)
  have hN_half_pos : 0 < N_half := by
    have : 4 ≤ q ^ 2 := by nlinarith
    omega
  have hβ_half : β.1 ^ N_half = -1 := by
    have h2 : (β.1 ^ N_half) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hN_half_mul, ← Units.val_pow_eq_pow_val β (q ^ 2 - 1), ← hcardK,
        hβ.pow_eq_one, Units.val_one]
    rcases sq_eq_one_iff.mp h2 with h1 | hm1
    · exfalso
      have hu1 : β ^ N_half = 1 := Units.ext (by simpa using h1)
      have hdvd := hβ.dvd_of_pow_eq_one N_half hu1
      rw [hcardK] at hdvd
      have hpos : 0 < q ^ 2 - 1 := by omega
      exact absurd (Nat.le_of_dvd hN_half_pos hdvd) (not_le.mpr (Nat.div_lt_self hpos (by decide)))
    · exact hm1
  let ε : K := β.1 ^ m₁
  have hε0 : ε ≠ 0 := pow_ne_zero m₁ β.ne_zero
  have hσε : σ ε = -ε := by
    rw [hσ.sigma_eq_pow_natCard]
    dsimp only [ε]
    rw [← pow_mul]
    have hdecomp : m₁ * q = m₁ + N_half := by
      have h2eq : 2 * (m₁ * q) = 2 * (m₁ + N_half) := by
        calc 2 * (m₁ * q) = (2 * m₁) * q := by ring
          _ = (q + 1) * q := by rw [hm₁2]
          _ = (q + 1) + (q ^ 2 - 1) := by zify [hq2_ge1]; ring
          _ = 2 * m₁ + 2 * N_half := by rw [hm₁2, hN_half_mul]
          _ = 2 * (m₁ + N_half) := by ring
      omega
    rw [hdecomp, pow_add, hβ_half, mul_neg_one]
  have hε2_eq : ε ^ 2 = β.1 ^ (q + 1) := by
    dsimp only [ε]
    rw [← pow_mul, mul_comm, hm₁2]
  have hε2_mem : ε ^ 2 ∈ F := by
    rw [CircleGeometry.mem_miquelianSubfield_iff, map_pow, hσε, neg_sq]
  let eps2F : F := ⟨ε ^ 2, hε2_mem⟩
  have heps2_nonsq : ¬ IsSquare eps2F := by
    rintro ⟨u, hu⟩
    have huK : ε ^ 2 = (u : K) ^ 2 := by
      have h := congrArg Subtype.val hu
      dsimp only [eps2F] at h
      push_cast at h
      rw [← sq] at h
      exact h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp huK with hpos | hneg
    · have hσu : σ ε = ε := by rw [hpos]; exact u.2
      have h2e : (2 : K) * ε = 0 := by
        calc (2 : K) * ε = ε - (-ε) := by ring
          _ = ε - σ ε := by rw [← hσε]
          _ = ε - ε := by rw [hσu]
          _ = 0 := sub_self ε
      exact htwoK ((mul_eq_zero.mp h2e).resolve_right hε0)
    · have hu_fix : σ (u : K) = (u : K) := u.2
      have hσu : σ ε = ε := by rw [hneg, map_neg, hu_fix]
      have h2e : (2 : K) * ε = 0 := by
        calc (2 : K) * ε = ε - (-ε) := by ring
          _ = ε - σ ε := by rw [← hσε]
          _ = ε - ε := by rw [hσu]
          _ = 0 := sub_self ε
      exact htwoK ((mul_eq_zero.mp h2e).resolve_right hε0)
  -- Step 2: Construct `Dhat₀ = C(ε, (b + 1) * ε^2, 1)` and conjugate via `ν : z ↦ -ε / z`
  -- to `E₀ = C(1, 1, -1 - b)`.
  have hd_hat : ε * σ ε + (((b + 1) * eps2F : F) : K) * ((1 : F) : K) ≠ 0 := by
    have hval : ε * σ ε + (((b + 1) * eps2F : F) : K) * ((1 : F) : K) = (b : K) * ε ^ 2 := by
      dsimp only [eps2F]
      push_cast
      rw [hσε]
      ring
    rw [hval]
    exact mul_ne_zero hb0K (pow_ne_zero 2 hε0)
  let Dhat₀ := orrCircle hσ hd_hat
  have hd_E : (1 : K) * σ 1 + ((1 : F) : K) * ((-1 - b : F) : K) ≠ 0 := by
    have hval : (1 : K) * σ 1 + ((1 : F) : K) * ((-1 - b : F) : K) = -(b : K) := by
      push_cast; simp; ring
    rw [hval]
    exact neg_ne_zero.mpr hb0K
  let E₀ := orrCircle hσ hd_E
  have hs_E : (-1 - b) * ((-1 - b) + 1) = s₀ ^ 2 := by
    calc (-1 - b) * ((-1 - b) + 1) = b * (b + 1) := by ring
      _ = s₀ ^ 2 := hs₀
  have h1_act : ∀ C : CircleGeometry.MiquelianCircle σ,
      (CircleGeometry.pglAut σ (CircleGeometry.affPGL (1 : Kˣ) 0)).circleEquiv C = C := by
    intro C
    apply Subtype.ext; ext z
    have hmem := (CircleGeometry.pglAut_mem_autSubgroup σ
      (CircleGeometry.affPGL (1 : Kˣ) 0)).mem_circleSet_iff
        ((CircleGeometry.pglAut σ (CircleGeometry.affPGL (1 : Kˣ) 0)).pointEquiv.symm z) C
    rw [Equiv.apply_symm_apply] at hmem
    change z ∈ ((CircleGeometry.pglAut σ (CircleGeometry.affPGL (1 : Kˣ) 0)).circleEquiv C).1 ↔
      ((CircleGeometry.pglAut σ (CircleGeometry.affPGL (1 : Kˣ) 0)).pointEquiv.symm z) ∈ C.1
        at hmem
    rw [hmem]
    have hpt :
        (CircleGeometry.pglAut σ (CircleGeometry.affPGL (1 : Kˣ) 0)).pointEquiv z = z := by
      cases z with
      | infty => exact CircleGeometry.affPGL_smul_infty _ _
      | coe x =>
        change CircleGeometry.pglToPermHom K _ (x : OnePoint K) = (x : OnePoint K)
        rw [CircleGeometry.affPGL_smul_coe]; simp
    have hpt_symm :
        (CircleGeometry.pglAut σ (CircleGeometry.affPGL (1 : Kˣ) 0)).pointEquiv.symm z = z :=
      (CircleGeometry.pglAut σ (CircleGeometry.affPGL (1 : Kˣ) 0)).pointEquiv.symm_apply_eq.mpr
        hpt.symm
    rw [hpt_symm]
  have hE₀_sec : IsPurelySecantToBundle σ E₀ :=
    (isPurelySecantToBundle_iff_affPGL hσ hodd E₀).mpr
      ⟨1, Or.inl ⟨-1 - b, hd_E, ⟨s₀, hs₀0, hs_E⟩, h1_act E₀⟩⟩
  have hE₀_nest : IsTNest σ (bundleOrbit σ β E₀) (q - 1) :=
    bundleOrbit_11b_isTNest hσ hodd hβ (-1 - b) hd_E s₀ hs₀0 hs_E
  let Mν : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun | 0, 0 => 0 | 0, 1 => -ε | 1, 0 => 1 | 1, 1 => 0
  have hMν_det : Mν.det ≠ 0 := by
    simp [Mν, Matrix.det_fin_two, hε0]
  let Gν : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' Mν (Ne.isUnit hMν_det)
  let ν : (CircleGeometry.miquelianPlane σ).autSubgroup :=
    ⟨CircleGeometry.pglAut σ (Matrix.ProjGenLinGroup.mk Gν),
      CircleGeometry.pglAut_mem_autSubgroup σ _⟩
  have hν_infty : ν.1.pointEquiv ∞ = ((0 : K) : OnePoint K) := by
    change CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk Gν) ∞ = _
    rw [CircleGeometry.pglToPermHom_mk_infty]
    simp [Gν, Mν]
  have hν_zero : ν.1.pointEquiv ((0 : K) : OnePoint K) = ∞ := by
    change CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk Gν) ((0 : K) : OnePoint K) = ∞
    rw [CircleGeometry.pglToPermHom_mk_coe]
    simp [Gν, Mν]
  have hν_coe : ∀ {x : K}, x ≠ 0 →
      ν.1.pointEquiv ((x : K) : OnePoint K) = (((-ε / x : K) : OnePoint K)) := by
    intro x hx0
    change CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk Gν) ((x : K) : OnePoint K) = _
    rw [CircleGeometry.pglToPermHom_mk_coe]
    simp [Gν, Mν, hx0]
  have hν_inv : ν * ν = 1 := by
    apply autSubgroup_ext_pointEquiv hσ
    intro z
    change ν.1.pointEquiv (ν.1.pointEquiv z) = z
    cases z with
    | infty => rw [hν_infty, hν_zero]
    | coe x =>
      by_cases hx0 : x = 0
      · subst hx0; rw [hν_zero, hν_infty]
      · have hne_neg : -ε / x ≠ 0 := div_ne_zero (neg_ne_zero.mpr hε0) hx0
        rw [hν_coe hx0, hν_coe hne_neg]
        congr 1; field_simp [hx0]
  have hν_Dhat₀ : ν.1.circleEquiv Dhat₀ = E₀ := by
    apply Subtype.ext
    ext z
    rw [circleEquiv_set_eq' ν Dhat₀, Set.mem_image]
    cases z with
    | infty =>
      simp only [E₀, coe_orrCircle, infty_mem_orrCircleSet_iff]
      refine ⟨?_, fun h ↦ absurd h (fun h0 ↦ hb1_ne0 (by linear_combination -h0))⟩
      rintro ⟨w, hwD, hw_inf⟩
      cases w with
      | infty =>
        simp [Dhat₀, infty_mem_orrCircleSet_iff] at hwD
      | coe x =>
        by_cases hx0 : x = 0
        · subst hx0
          simp only [Dhat₀, coe_orrCircle, coe_mem_orrCircleSet_iff,
            map_zero, mul_zero, sub_zero, zero_sub, neg_eq_zero] at hwD
          have h0 : ((b + 1) * eps2F : F) = 0 := Subtype.ext hwD
          exact absurd h0 (mul_ne_zero hb1_ne0 (fun h ↦ heps2_nonsq (h ▸ ⟨0, by simp⟩)))
        · rw [hν_coe hx0] at hw_inf
          exact False.elim (OnePoint.coe_ne_infty _ hw_inf)
    | coe y =>
      by_cases hy0 : y = 0
      · subst hy0
        simp only [E₀, coe_orrCircle, coe_mem_orrCircleSet_iff, map_zero,
          mul_zero, sub_zero, zero_sub, neg_eq_zero]
        refine ⟨?_, fun h ↦ absurd h one_ne_zero⟩
        rintro ⟨w, hwD, hw0⟩
        cases w with
        | infty =>
          simp [Dhat₀, infty_mem_orrCircleSet_iff] at hwD
        | coe x =>
          by_cases hx0 : x = 0
          · subst hx0
            rw [hν_zero] at hw0
            exact False.elim (OnePoint.infty_ne_coe _ hw0)
          · rw [hν_coe hx0, OnePoint.coe_eq_coe] at hw0
            exact False.elim (div_ne_zero (neg_ne_zero.mpr hε0) hx0 hw0)
      · have hy_ne : -ε / y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hε0) hy0
        have hpre_y : ν.1.pointEquiv (((-ε / y : K) : OnePoint K)) = ((y : K) : OnePoint K) := by
          rw [hν_coe hy_ne]
          congr 1; field_simp [hy0]
        refine ⟨?_, fun hyE ↦ ⟨((-ε / y : K) : OnePoint K), ?_, hpre_y⟩⟩
        · rintro ⟨w, hwD, hwy⟩
          have hw_eq : w = ((-ε / y : K) : OnePoint K) :=
            ν.1.pointEquiv.injective (hwy.trans hpre_y.symm)
          rw [hw_eq] at hwD
          simp only [Dhat₀, E₀, coe_orrCircle, coe_mem_orrCircleSet_iff, map_one, one_mul] at hwD ⊢
          have hσy : σ y ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hy0
          have hcalc : ((1 : F) : K) * (-ε / y) * σ (-ε / y) - σ ε * (-ε / y) -
              ε * σ (-ε / y) - (((b + 1) * eps2F : F) : K) =
              (ε ^ 2 / (y * σ y)) * (((-1 - b : F) : K) * y * σ y - y - σ y - 1) := by
            dsimp only [eps2F]
            push_cast
            rw [map_div₀, map_neg, hσε]
            field_simp [hy0, hσy]
            ring
          rw [hcalc] at hwD
          have hfac_ne : ε ^ 2 / (y * σ y) ≠ 0 :=
            div_ne_zero (pow_ne_zero 2 hε0) (mul_ne_zero hy0 hσy)
          have hres := (mul_eq_zero.mp hwD).resolve_left hfac_ne
          simpa using hres
        · simp only [Dhat₀, E₀, coe_orrCircle, coe_mem_orrCircleSet_iff, map_one, one_mul] at hyE ⊢
          have hσy : σ y ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hy0
          have hcalc : ((1 : F) : K) * (-ε / y) * σ (-ε / y) - σ ε * (-ε / y) -
              ε * σ (-ε / y) - (((b + 1) * eps2F : F) : K) =
              (ε ^ 2 / (y * σ y)) * (((-1 - b : F) : K) * y * σ y - y - σ y - 1) := by
            dsimp only [eps2F]
            push_cast
            rw [map_div₀, map_neg, hσε]
            field_simp [hy0, hσy]
            ring
          have hyE' : ((-1 - b : F) : K) * y * σ y - y - σ y - 1 = 0 := by simpa using hyE
          rw [hcalc, hyE', mul_zero]
  have hν_comm_gen : ν * bundleCyclicGen σ β = (bundleCyclicGen σ β)⁻¹ * ν := by
    apply autSubgroup_ext_pointEquiv hσ
    intro z
    change ν.1.pointEquiv ((bundleCyclicGen σ β).1.pointEquiv z) =
      ((bundleCyclicGen σ β)⁻¹).1.pointEquiv (ν.1.pointEquiv z)
    have hinv_coe : ∀ w : OnePoint K,
        ((bundleCyclicGen σ β)⁻¹).1.pointEquiv w =
          (bundleCyclicGen σ β).1.pointEquiv.symm w := fun _ ↦ rfl
    rw [hinv_coe]
    apply ((bundleCyclicGen σ β).1.pointEquiv.eq_symm_apply).mpr
    cases z with
    | infty =>
      rw [bundleCyclicGen_apply_infty, hν_infty, bundleCyclicGen_apply_zero]
    | coe x =>
      by_cases hx0 : x = 0
      · subst hx0
        rw [bundleCyclicGen_apply_zero, hν_zero, bundleCyclicGen_apply_infty]
      · have hβx0 : β.1 ^ (q + 1) * x ≠ 0 := mul_ne_zero (pow_ne_zero _ β.ne_zero) hx0
        rw [bundleCyclicGen_apply_coe, hν_coe hβx0, hν_coe hx0, bundleCyclicGen_apply_coe]
        congr 1
        change β.1 ^ (q + 1) * (-ε / (β.1 ^ (q + 1) * x)) = -ε / x
        field_simp [hx0]
  have hν_bundle : ∀ C ∈ zeroInftyBundle σ, ν.1.circleEquiv C ∈ zeroInftyBundle σ := by
    intro C ⟨h0C, hinfC⟩
    rw [mem_zeroInftyBundle_iff, circleEquiv_set_eq' ν C, Set.mem_image, Set.mem_image]
    exact ⟨⟨∞, hinfC, hν_infty⟩, ⟨((0 : K) : OnePoint K), h0C, hν_zero⟩⟩
  have hDhat₀_sec : IsPurelySecantToBundle σ Dhat₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have : ∞ ∈ (ν.1.circleEquiv Dhat₀).1 := by
        rw [circleEquiv_set_eq' ν Dhat₀]; exact ⟨((0 : K) : OnePoint K), h0, hν_zero⟩
      rw [hν_Dhat₀] at this
      exact hE₀_sec.2.1 this
    · intro hinf
      have : ((0 : K) : OnePoint K) ∈ (ν.1.circleEquiv Dhat₀).1 := by
        rw [circleEquiv_set_eq' ν Dhat₀]; exact ⟨∞, hinf, hν_infty⟩
      rw [hν_Dhat₀] at this
      exact hE₀_sec.1 this
    · intro C hC
      have hinter_eq : (ν.1.circleEquiv Dhat₀).1 ∩ (ν.1.circleEquiv C).1 =
          ν.1.pointEquiv '' (Dhat₀.1 ∩ C.1) := by
        rw [circleEquiv_set_eq' ν Dhat₀, circleEquiv_set_eq' ν C,
          Set.image_inter ν.1.pointEquiv.injective]
      have hcard := hE₀_sec.2.2 (ν.1.circleEquiv C) (hν_bundle C hC)
      rw [← hν_Dhat₀, hinter_eq, Set.ncard_image_of_injective _ ν.1.pointEquiv.injective] at hcard
      exact hcard
  have hmul_inv_pow : ∀ m : ℕ,
      bundleCyclicGen σ β ^ m * ((bundleCyclicGen σ β)⁻¹ ^ m) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ, mul_assoc (bundleCyclicGen σ β),
        ← mul_assoc (bundleCyclicGen σ β ^ k), ih, one_mul, mul_inv_cancel]
  have hν_orbit : ν.1.circleEquiv '' bundleOrbit σ β Dhat₀ = bundleOrbit σ β E₀ := by
    ext E
    simp only [Set.mem_image, bundleOrbit_def, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      let j : Fin (q - 1) := ⟨(q - 1 - i.1) % (q - 1), Nat.mod_lt _ hq1_pos⟩
      refine ⟨j, ?_⟩
      have hpow_conj : ν * (bundleCyclicGen σ β ^ i.1) = (bundleCyclicGen σ β ^ j.1) * ν := by
        have hstep : ∀ m : ℕ, ν * (bundleCyclicGen σ β ^ m) =
            ((bundleCyclicGen σ β)⁻¹ ^ m) * ν := by
          intro m; induction m with
          | zero => simp
          | succ r ih =>
            rw [pow_succ', ← mul_assoc, hν_comm_gen, mul_assoc, ih, ← mul_assoc, ← pow_succ']
        rw [hstep i.1]
        congr 1
        have hper := bundleCyclicGen_pow_card hσ hβ
        have hi_lt : i.1 < q - 1 := i.isLt
        by_cases hi0 : i.1 = 0
        · simp [j, hi0]
        · have hj_val : j.1 = q - 1 - i.1 := Nat.mod_eq_of_lt (by omega)
          have hsum : i.1 + j.1 = q - 1 := by omega
          apply mul_left_cancel (a := bundleCyclicGen σ β ^ i.1)
          calc bundleCyclicGen σ β ^ i.1 * ((bundleCyclicGen σ β)⁻¹ ^ i.1) = 1 :=
                hmul_inv_pow i.1
            _ = bundleCyclicGen σ β ^ (q - 1) := hper.symm
            _ = bundleCyclicGen σ β ^ (i.1 + j.1) := by rw [hsum]
            _ = bundleCyclicGen σ β ^ i.1 * bundleCyclicGen σ β ^ j.1 := pow_add _ _ _
      have hact := congrArg (fun g : (CircleGeometry.miquelianPlane σ).autSubgroup ↦
        g.1.circleEquiv Dhat₀) hpow_conj
      change ν.1.circleEquiv ((bundleCyclicGen σ β ^ i.1).1.circleEquiv Dhat₀) =
        (bundleCyclicGen σ β ^ j.1).1.circleEquiv (ν.1.circleEquiv Dhat₀) at hact
      rw [hact, hν_Dhat₀]
    · rintro ⟨j, rfl⟩
      let i : Fin (q - 1) := ⟨(q - 1 - j.1) % (q - 1), Nat.mod_lt _ hq1_pos⟩
      refine ⟨(bundleCyclicGen σ β ^ i.1).1.circleEquiv Dhat₀, ⟨i, rfl⟩, ?_⟩
      have hpow_conj : ν * (bundleCyclicGen σ β ^ i.1) = (bundleCyclicGen σ β ^ j.1) * ν := by
        have hstep : ∀ m : ℕ, ν * (bundleCyclicGen σ β ^ m) =
            ((bundleCyclicGen σ β)⁻¹ ^ m) * ν := by
          intro m; induction m with
          | zero => simp
          | succ r ih =>
            rw [pow_succ', ← mul_assoc, hν_comm_gen, mul_assoc, ih, ← mul_assoc, ← pow_succ']
        rw [hstep i.1]
        congr 1
        have hper := bundleCyclicGen_pow_card hσ hβ
        have hj_lt : j.1 < q - 1 := j.isLt
        by_cases hj0 : j.1 = 0
        · simp [i, hj0]
        · have hi_val : i.1 = q - 1 - j.1 := Nat.mod_eq_of_lt (by omega)
          have hsum : i.1 + j.1 = q - 1 := by omega
          apply mul_left_cancel (a := bundleCyclicGen σ β ^ i.1)
          calc bundleCyclicGen σ β ^ i.1 * ((bundleCyclicGen σ β)⁻¹ ^ i.1) = 1 :=
                hmul_inv_pow i.1
            _ = bundleCyclicGen σ β ^ (q - 1) := hper.symm
            _ = bundleCyclicGen σ β ^ (i.1 + j.1) := by rw [hsum]
            _ = bundleCyclicGen σ β ^ i.1 * bundleCyclicGen σ β ^ j.1 := pow_add _ _ _
      have hact := congrArg (fun g : (CircleGeometry.miquelianPlane σ).autSubgroup ↦
        g.1.circleEquiv Dhat₀) hpow_conj
      change ν.1.circleEquiv ((bundleCyclicGen σ β ^ i.1).1.circleEquiv Dhat₀) =
        (bundleCyclicGen σ β ^ j.1).1.circleEquiv (ν.1.circleEquiv Dhat₀) at hact
      rw [hact, hν_Dhat₀]
  have hDhat₀_card : (bundleOrbit σ β Dhat₀).ncard = q - 1 := by
    have hc := hE₀_nest.2
    rwa [← hν_orbit, Set.ncard_image_of_injective _ ν.1.circleEquiv.injective] at hc
  have hDhat₀_nest : IsTNest σ (bundleOrbit σ β Dhat₀) (q - 1) :=
    bundleOrbit_isTNest_of_ncard_eq hσ hβ hDhat₀_sec hDhat₀_card
  have hDhat₀_rep : IsBruckReplaceableNest σ (bundleOrbit σ β Dhat₀) :=
    isBruckReplaceableNest_bundleOrbit hσ hodd hβ hDhat₀_sec hDhat₀_nest
  -- Step 3: Prove every circle in `bundleOrbit σ β D₀` is disjoint from every circle in
  -- `bundleOrbit σ β Dhat₀` via the discriminant ratio `Δ(Dhat₀, C) = eps2F * Δ(D₀, C)`.
  have hD₀_sec : IsPurelySecantToBundle σ D₀ :=
    (isPurelySecantToBundle_iff_affPGL hσ hodd D₀).mpr
      ⟨1, Or.inl ⟨b, hd, ⟨s₀, hs₀0, hs₀⟩, h1_act D₀⟩⟩
  have hdisj₀ : ∀ C₁ ∈ bundleOrbit σ β D₀, ∀ C₂ ∈ bundleOrbit σ β Dhat₀, Disjoint C₁.1 C₂.1 := by
    intro C₁ hC₁ C₂ hC₂
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hz_nest₁ : z ∈ nestPoints σ (bundleOrbit σ β D₀) :=
      (mem_nestPoints_iff σ _ z).mpr ⟨C₁, hC₁, hz₁⟩
    have hz_nest₂ : z ∈ nestPoints σ (bundleOrbit σ β Dhat₀) :=
      (mem_nestPoints_iff σ _ z).mpr ⟨C₂, hC₂, hz₂⟩
    obtain ⟨hz0, hzinf, hsec₁⟩ := (mem_nestPoints_bundleOrbit_iff hσ hβ hD₀_sec z).mp hz_nest₁
    obtain ⟨_, _, hsec₂⟩ := (mem_nestPoints_bundleOrbit_iff hσ hβ hDhat₀_sec z).mp hz_nest₂
    set C := (existsUnique_zeroInftyBundle_mem hσ hz0 hzinf).choose
    have hC_mem : C ∈ zeroInftyBundle σ :=
      (existsUnique_zeroInftyBundle_mem hσ hz0 hzinf).choose_spec.1.1
    obtain ⟨μ, hdC, hC_eq⟩ := exists_orrCircle_of_mem_zeroInftyBundle hσ hC_mem
    have hne₁ : D₀.1 ≠ C.1 := fun h ↦ hD₀_sec.1 (h ▸ hC_mem.1)
    have hne₂ : Dhat₀.1 ≠ C.1 := fun h ↦ hDhat₀_sec.1 (h ▸ hC_mem.1)
    have hnonsq₁ : ¬ IsSquare (orrDiscriminant σ hσ.2 1 1 b μ 0 0) := by
      have htri := (orrDiscriminant_trichotomy hσ hodd hd hdC (by simpa [D₀, hC_eq] using hne₁)).2.2
      exact htri.mp (by simpa [D₀, hC_eq] using hsec₁)
    have hnonsq₂ : ¬ IsSquare (orrDiscriminant σ hσ.2 ε ((b + 1) * eps2F) 1 μ 0 0) := by
      have htri := (orrDiscriminant_trichotomy hσ hodd hd_hat hdC
        (by simpa [Dhat₀, hC_eq] using hne₂)).2.2
      exact htri.mp (by simpa [Dhat₀, hC_eq] using hsec₂)
    have hdisc_rel : orrDiscriminant σ hσ.2 ε ((b + 1) * eps2F) 1 μ 0 0 =
        eps2F * orrDiscriminant σ hσ.2 1 1 b μ 0 0 := by
      have hfourK : (4 : K) ≠ 0 := by
        calc (4 : K) = 2 * 2 := by ring
          _ ≠ 0 := mul_ne_zero htwoK htwoK
      ext
      rw [Subfield.coe_mul, orrDiscriminant_def, orrDiscriminant_def,
        orrMatrix_def, orrMatrix_def, orrMatrix_def]
      dsimp only [eps2F]
      simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.of_apply,
        Subfield.coe_mul, Subfield.coe_add, Subfield.coe_one, Subfield.coe_zero,
        map_one, hσε]
      field_simp [htwoK, hfourK]
      ring
    -- Product of two nonsquares `eps2F` and `Δ(D₀, C)` in `F` is a square, contradicting `hnonsq₂`.
    have hprod_sq : IsSquare (eps2F * orrDiscriminant σ hσ.2 1 1 b μ 0 0) := by
      let Δ₁ := orrDiscriminant σ hσ.2 1 1 b μ 0 0
      let m₀ := (q - 1) / 2
      have hm₀2 : 2 * m₀ = q - 1 :=
        Nat.two_mul_div_two_of_even (Nat.Odd.sub_odd hq_odd odd_one)
      have hF_card : Fintype.card F = q := (Nat.card_eq_fintype_card).symm
      have hdiv2 : Fintype.card F / 2 = m₀ := by omega
      have heps0 : eps2F ≠ 0 := fun h0 ↦ heps2_nonsq (h0 ▸ ⟨0, by simp⟩)
      have hΔ₁0 : Δ₁ ≠ 0 := by
        intro h0
        apply hnonsq₁
        dsimp only [Δ₁] at h0
        rw [h0]
        exact ⟨0, by simp⟩
      have h_eq : (eps2F * Δ₁) ^ m₀ = 1 := by
        have heps_pow : eps2F ^ m₀ = -1 := by
          have h2 : (eps2F ^ m₀) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, hm₀2, ← hF_card]
            exact FiniteField.pow_card_sub_one_eq_one eps2F heps0
          rcases sq_eq_one_iff.mp h2 with h1 | hm1
          · exfalso
            rw [← hdiv2] at h1
            obtain ⟨u, hu⟩ := (FiniteField.isSquare_iff hodd heps0).mpr h1
            exact heps2_nonsq ⟨u, hu⟩
          · exact hm1
        have hΔ₁_pow : Δ₁ ^ m₀ = -1 := by
          have h2 : (Δ₁ ^ m₀) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, hm₀2, ← hF_card]
            exact FiniteField.pow_card_sub_one_eq_one Δ₁ hΔ₁0
          rcases sq_eq_one_iff.mp h2 with h1 | hm1
          · exfalso
            rw [← hdiv2] at h1
            obtain ⟨u, hu⟩ := (FiniteField.isSquare_iff hodd hΔ₁0).mpr h1
            exact hnonsq₁ ⟨u, hu⟩
          · exact hm1
        rw [mul_pow, heps_pow, hΔ₁_pow, neg_one_mul, neg_neg]
      rw [← hdiv2] at h_eq
      obtain ⟨u, hu⟩ := (FiniteField.isSquare_iff hodd (mul_ne_zero heps0 hΔ₁0)).mpr h_eq
      exact ⟨u, hu⟩
    rw [← hdisc_rel] at hprod_sq
    exact hnonsq₂ hprod_sq
  -- Step 4: Pull back `Dhat₀` along `γInvSub` (`x ↦ dU⁻¹ x`) to obtain `Dhat` for general `D`.
  let γSub : (CircleGeometry.miquelianPlane σ).autSubgroup :=
    ⟨γ, CircleGeometry.pglAut_mem_autSubgroup σ _⟩
  let γInvSub : (CircleGeometry.miquelianPlane σ).autSubgroup :=
    ⟨CircleGeometry.pglAut σ (CircleGeometry.affPGL dU⁻¹ 0),
      CircleGeometry.pglAut_mem_autSubgroup σ _⟩
  have hγ_zero : γ.1.pointEquiv ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) := by
    change CircleGeometry.pglToPermHom K (CircleGeometry.affPGL dU 0) ((0 : K) : OnePoint K) = _
    rw [CircleGeometry.affPGL_smul_coe]; simp
  have hγ_infty : γ.1.pointEquiv ∞ = ∞ := CircleGeometry.affPGL_smul_infty dU 0
  have hγ_inv_pt : ∀ w : OnePoint K, γ.1.pointEquiv (γInvSub.1.pointEquiv w) = w := by
    intro w
    cases w with
    | infty =>
      have h1 : γInvSub.1.pointEquiv ∞ = ∞ := CircleGeometry.affPGL_smul_infty dU⁻¹ 0
      rw [h1, hγ_infty]
    | coe x =>
      change CircleGeometry.pglToPermHom K (CircleGeometry.affPGL dU 0)
        (CircleGeometry.pglToPermHom K (CircleGeometry.affPGL dU⁻¹ 0) _) = _
      rw [CircleGeometry.affPGL_smul_coe, CircleGeometry.affPGL_smul_coe]
      simp
  let Dhat := γInvSub.1.circleEquiv Dhat₀
  have hγDhat : γ.1.circleEquiv Dhat = Dhat₀ := by
    have hprod : γSub * γInvSub = 1 := autSubgroup_ext_pointEquiv hσ hγ_inv_pt
    exact congrArg (fun g : (CircleGeometry.miquelianPlane σ).autSubgroup ↦
      g.1.circleEquiv Dhat₀) hprod
  have hDhat_sec : IsPurelySecantToBundle σ Dhat := by
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have : ((0 : K) : OnePoint K) ∈ Dhat₀.1 := by
        rw [← hγDhat, circleEquiv_set_eq' γSub Dhat]
        exact ⟨((0 : K) : OnePoint K), h0, hγ_zero⟩
      exact hDhat₀_sec.1 this
    · intro hinf
      have : ∞ ∈ Dhat₀.1 := by
        rw [← hγDhat, circleEquiv_set_eq' γSub Dhat]
        exact ⟨∞, hinf, hγ_infty⟩
      exact hDhat₀_sec.2.1 this
    · intro C hC
      have hγC_mem : γ.1.circleEquiv C ∈ zeroInftyBundle σ := by
        rw [mem_zeroInftyBundle_iff, circleEquiv_set_eq' γSub C, Set.mem_image, Set.mem_image]
        exact ⟨⟨((0 : K) : OnePoint K), hC.1, hγ_zero⟩, ⟨∞, hC.2, hγ_infty⟩⟩
      have hinter_eq : Dhat₀.1 ∩ (γ.1.circleEquiv C).1 = γ.1.pointEquiv '' (Dhat.1 ∩ C.1) := by
        rw [← hγDhat, circleEquiv_set_eq' γSub Dhat, circleEquiv_set_eq' γSub C,
          Set.image_inter γ.1.pointEquiv.injective]
      have hcard := hDhat₀_sec.2.2 (γ.1.circleEquiv C) hγC_mem
      rwa [hinter_eq, Set.ncard_image_of_injective _ γ.1.pointEquiv.injective] at hcard
  have hDhat_orb : bundleOrbit σ β Dhat = γInvSub.1.circleEquiv '' bundleOrbit σ β Dhat₀ :=
    bundleOrbit_affPGL_zero σ β dU⁻¹ Dhat₀
  have hDhat_nest : IsTNest σ (bundleOrbit σ β Dhat) (q - 1) := by
    apply bundleOrbit_isTNest_of_ncard_eq hσ hβ hDhat_sec
    rw [hDhat_orb, Set.ncard_image_of_injective _ γInvSub.1.circleEquiv.injective, hDhat₀_card]
  have hDhat_rep : IsBruckReplaceableNest σ (bundleOrbit σ β Dhat) := by
    have hbase := hDhat₀_rep
    rw [← hγDhat, bundleOrbit_affPGL_zero σ β dU Dhat] at hbase
    exact isBruckReplaceableNest_of_affPGL_zero dU hbase
  refine ⟨Dhat, hDhat_sec, hDhat_nest, hDhat_rep, ?_⟩
  intro C₁ hC₁ C₂ hC₂
  rw [hDhat_orb] at hC₂
  rcases hC₂ with ⟨C₂₀, hC₂₀, rfl⟩
  have hγC₁ : γ.1.circleEquiv C₁ ∈ bundleOrbit σ β D₀ := by
    have hγD_eq' : γ.1.circleEquiv D = D₀ := hγD_eq
    rw [← hγD_eq', bundleOrbit_affPGL_zero σ β dU D]
    exact ⟨C₁, hC₁, rfl⟩
  have hdisj_img := hdisj₀ (γ.1.circleEquiv C₁) hγC₁ C₂₀ hC₂₀
  rw [Set.disjoint_left] at hdisj_img ⊢
  intro z hz₁ hz₂
  have hz₂' : γ.1.pointEquiv z ∈ C₂₀.1 := by
    rw [circleEquiv_set_eq' γInvSub C₂₀] at hz₂
    rcases hz₂ with ⟨w, hw, hwz⟩
    have hw_eq : w = γ.1.pointEquiv z := by
      rw [← hγ_inv_pt w, hwz]
    rwa [hw_eq] at hw
  have hz₁' : γ.1.pointEquiv z ∈ (γ.1.circleEquiv C₁).1 := by
    rw [circleEquiv_set_eq' γSub C₁]; exact ⟨z, hz₁, rfl⟩
  exact hdisj_img hz₁' hz₂'

end CompanionNests

end Papers.arxiv_2610_05514
