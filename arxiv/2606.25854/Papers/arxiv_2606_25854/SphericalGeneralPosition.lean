module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25854.SphericalGeometry
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Spherical General-Position Perturbation

Local stereographic quadric-avoidance and arbitrary-precision spherical general-position
perturbation `exists_inSphericalGeneralPosition_approx` for finite sets $X \subset S^d$ ($d \ge 1$)
for `arXiv:2606.25854v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.exists_inSphericalGeneralPosition_approx`:
  for any finite $X \subset S^d$ ($d \ge 1$) and $\varepsilon > 0$, existence of $X' \subset S^d$
  in spherical general position of the same cardinality within geodesic distance $< \varepsilon$
  and satisfying $\mathrm{cov\,rad}(X') \le \mathrm{cov\,rad}(X) + \varepsilon$.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`, Section 2.1 and
  Section 5.1): `\label{subsec:delaunay_triangulations}`,
  `\label{lem:circumradius_diameter_density}` (`exists_inSphericalGeneralPosition_approx`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset Filter Topology
open scoped RealInnerProductSpace


/-- Tangent-orthocomplement stereographic map at $x_0 \in S^d$ used for local general-position
perturbations. -/
private noncomputable def localStereo {d : ℕ} (x₀ : SpherePt d)
    (y : (ℝ ∙ (x₀ : EucSpace (d + 1)))ᗮ) : SpherePt d :=
  ⟨(1 + ‖y‖ ^ 2)⁻¹ •
      ((1 - ‖y‖ ^ 2) • (x₀ : EucSpace (d + 1)) + (2 : ℝ) • (y : EucSpace (d + 1))),
    by
      have horth : ⟪(x₀ : EucSpace (d + 1)), (y : EucSpace (d + 1))⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
      have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
      have hnorm_num : ‖(1 - ‖y‖ ^ 2) • (x₀ : EucSpace (d + 1)) +
          (2 : ℝ) • (y : EucSpace (d + 1))‖ = 1 + ‖y‖ ^ 2 := by
        have hsq : ‖(1 - ‖y‖ ^ 2) • (x₀ : EucSpace (d + 1)) +
            (2 : ℝ) • (y : EucSpace (d + 1))‖ ^ 2 = (1 + ‖y‖ ^ 2) ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            norm_coe_spherePt, Submodule.norm_coe, mul_one, sq_abs, abs_two, inner_smul_left,
            inner_smul_right, horth]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) hpos.le).mp hsq
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, hnorm_num,
        inv_mul_cancel₀ hpos.ne']⟩

private theorem sphereDist_localStereo_le {d : ℕ} (x₀ : SpherePt d)
    (y : (ℝ ∙ (x₀ : EucSpace (d + 1)))ᗮ) :
    TauCeti.sphereDist (localStereo x₀ y) x₀ ≤ Real.pi * ‖y‖ := by
  have horth : ⟪(x₀ : EucSpace (d + 1)), (y : EucSpace (d + 1))⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
  have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hnorm_le : ‖(localStereo x₀ y : EucSpace (d + 1)) - (x₀ : EucSpace (d + 1))‖ ≤ 2 * ‖y‖ := by
    have hdiff : (localStereo x₀ y : EucSpace (d + 1)) - (x₀ : EucSpace (d + 1)) =
        (1 + ‖y‖ ^ 2)⁻¹ • ((-2 * ‖y‖ ^ 2) • (x₀ : EucSpace (d + 1)) +
          (2 : ℝ) • (y : EucSpace (d + 1))) := by
      calc
        (localStereo x₀ y : EucSpace (d + 1)) - (x₀ : EucSpace (d + 1))
            = (1 + ‖y‖ ^ 2)⁻¹ •
                ((1 - ‖y‖ ^ 2) • (x₀ : EucSpace (d + 1)) + (2 : ℝ) • (y : EucSpace (d + 1))) -
                (1 + ‖y‖ ^ 2)⁻¹ • ((1 + ‖y‖ ^ 2) • (x₀ : EucSpace (d + 1))) := by
              rw [inv_smul_smul₀ hpos.ne']; rfl
        _ = (1 + ‖y‖ ^ 2)⁻¹ •
              ((-2 * ‖y‖ ^ 2) • (x₀ : EucSpace (d + 1)) + (2 : ℝ) • (y : EucSpace (d + 1))) := by
            rw [← smul_sub]
            congr 1
            module
    have hsq : ‖(localStereo x₀ y : EucSpace (d + 1)) - (x₀ : EucSpace (d + 1))‖ ^ 2 ≤
        (2 * ‖y‖) ^ 2 := by
      rw [hdiff, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, mul_pow, norm_add_sq_real,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_coe_spherePt,
        Submodule.norm_coe, mul_one, sq_abs, abs_two, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, horth]
      have hrew : (1 + ‖y‖ ^ 2)⁻¹ ^ 2 *
          ((-2 * ‖y‖ ^ 2) ^ 2 + 2 * ((-2 * ‖y‖ ^ 2) * (2 * 0)) + (2 * ‖y‖) ^ 2) =
          4 * ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by
        field_simp [hpos.ne']; ring
      rw [hrew]
      calc
        4 * ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ≤ 4 * ‖y‖ ^ 2 / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith [sq_nonneg ‖y‖])
        _ = (2 * ‖y‖) ^ 2 := by ring
    nlinarith [norm_nonneg ((localStereo x₀ y : EucSpace (d + 1)) - (x₀ : EucSpace (d + 1))),
      norm_nonneg y]
  have hlow := TauCeti.two_div_pi_mul_sphereDist_le_norm_sub (localStereo x₀ y) x₀
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left (hlow.trans hnorm_le) (div_nonneg hpi.le zero_le_two)
  calc
    TauCeti.sphereDist (localStereo x₀ y) x₀
        = (Real.pi / 2) * (2 / Real.pi * TauCeti.sphereDist (localStereo x₀ y) x₀) := by
          field_simp [hpi.ne']
    _ ≤ (Real.pi / 2) * (2 * ‖y‖) := hmul
    _ = Real.pi * ‖y‖ := by ring

/-- Open-ball shrinking lemma on a nontrivial inner product space: any open ball contains a smaller
open ball avoiding a nontrivial quadric
$\alpha \lVert y \rVert^2 + 2 \langle b, y \rangle + \gamma = 0$. -/
private theorem exists_ball_subset_quadric_ne_zero {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [Nontrivial W] {c₀ : W} {ρ : ℝ} (hρ : 0 < ρ)
    {α γ : ℝ} {b : W} (hne : ¬(α = 0 ∧ b = 0 ∧ γ = 0)) :
    ∃ c' : W, ∃ ρ' : ℝ, 0 < ρ' ∧ Metric.ball c' ρ' ⊆ Metric.ball c₀ ρ ∧
      ∀ y ∈ Metric.ball c' ρ', α * ‖y‖ ^ 2 + 2 * ⟪b, y⟫ + γ ≠ 0 := by
  classical
  let q : W → ℝ := fun y ↦ α * ‖y‖ ^ 2 + 2 * ⟪b, y⟫ + γ
  have hq_cont : Continuous q := by
    refine (((continuous_const.mul (continuous_norm.pow 2)).add
      (continuous_const.mul (continuous_const.inner continuous_id))).add continuous_const)
  obtain ⟨c₁, hc₁_ball, hqc₁⟩ : ∃ c₁ ∈ Metric.ball c₀ ρ, q c₁ ≠ 0 := by
    by_cases h0 : q c₀ ≠ 0
    · exact ⟨c₀, Metric.mem_ball_self hρ, h0⟩
    · push Not at h0
      obtain ⟨v₀, hv₀_norm⟩ := exists_norm_eq W zero_le_one
      let g : W := α • c₀ + b
      let v : W := if g ≠ 0 then ‖g‖⁻¹ • g else v₀
      have hv_norm : ‖v‖ = 1 := by
        dsimp [v]
        by_cases hg : g ≠ 0
        · rw [ite_eq_left hg, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
        · rw [ite_eq_right hg]; exact hv₀_norm
      have hexp : ∀ t : ℝ, q (c₀ + t • v) = α * t ^ 2 + 2 * ⟪g, v⟫ * t := by
        intro t
        dsimp [q, g]
        rw [norm_add_sq_real, norm_smul, hv_norm, mul_one, Real.norm_eq_abs, sq_abs,
          inner_add_right, inner_smul_right, inner_add_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
        rw [inner_smul_right]
        dsimp [q] at h0
        linarith
      have hAB_ne : ¬(α = 0 ∧ ⟪g, v⟫ = 0) := by
        rintro ⟨hα0, hgv0⟩
        have hg_eq_b : g = b := by simp [g, hα0]
        by_cases hgb : g ≠ 0
        · have hv_eq : v = ‖g‖⁻¹ • g := ite_eq_left hgb
          rw [hv_eq, inner_smul_right, real_inner_self_eq_norm_sq] at hgv0
          have hn0 : ‖g‖ = 0 := by
            have : ‖g‖⁻¹ * ‖g‖ ^ 2 = ‖g‖ := by field_simp [norm_ne_zero_iff.mpr hgb]
            linarith
          exact hgb (norm_eq_zero.mp hn0)
        · push Not at hgb
          have hb0 : b = 0 := hg_eq_b ▸ hgb
          have hγ0 : γ = 0 := by
            have h0' := h0
            dsimp [q] at h0'
            rw [hα0, hb0, inner_zero_left] at h0'
            linarith
          exact hne ⟨hα0, hb0, hγ0⟩
      let t₁ : ℝ := ρ / 3
      let t₂ : ℝ := ρ / 2
      have ht₁_ball : c₀ + t₁ • v ∈ Metric.ball c₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one,
          Real.norm_of_nonneg (by positivity)]
        dsimp [t₁]; linarith
      have ht₂_ball : c₀ + t₂ • v ∈ Metric.ball c₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one,
          Real.norm_of_nonneg (by positivity)]
        dsimp [t₂]; linarith
      by_cases hq1 : q (c₀ + t₁ • v) ≠ 0
      · exact ⟨c₀ + t₁ • v, ht₁_ball, hq1⟩
      · refine ⟨c₀ + t₂ • v, ht₂_ball, fun hq2 ↦ hAB_ne ?_⟩
        push Not at hq1
        rw [hexp t₁] at hq1
        rw [hexp t₂] at hq2
        have ht₁_pos : 0 < t₁ := by positivity
        have ht₂_pos : 0 < t₂ := by positivity
        have hl1 : α * t₁ + 2 * ⟪g, v⟫ = 0 :=
          mul_right_cancel₀ ht₁_pos.ne' (by linear_combination hq1)
        have hl2 : α * t₂ + 2 * ⟪g, v⟫ = 0 :=
          mul_right_cancel₀ ht₂_pos.ne' (by linear_combination hq2)
        have hdiff_t : t₂ - t₁ ≠ 0 := by dsimp [t₁, t₂]; linarith
        have hα0 : α = 0 := mul_right_cancel₀ hdiff_t (by linear_combination hl2 - hl1)
        rw [hα0, zero_mul, zero_add] at hl1
        exact ⟨hα0, by linarith⟩
  have hopen : IsOpen (Metric.ball c₀ ρ ∩ {y : W | q y ≠ 0}) :=
    Metric.isOpen_ball.inter (isOpen_ne.preimage hq_cont)
  obtain ⟨ρ', hρ'_pos, hsub⟩ := Metric.isOpen_iff.mp hopen c₁ ⟨hc₁_ball, hqc₁⟩
  exact ⟨c₁, ρ', hρ'_pos, fun y hy ↦ (hsub hy).1, fun y hy ↦ (hsub hy).2⟩

/-- Simultaneous avoidance of finitely many spherical circles inside `sphereBallVolume x₀ δ` for
$d \ge 1$. -/
private theorem exists_mem_sphereBall_forall_inner_ne {d : ℕ} (hd : 1 ≤ d) (x₀ : SpherePt d)
    {δ : ℝ} (hδ : 0 < δ) {ι : Type*} (I : Finset ι) (u : ι → SpherePt d) (c : ι → ℝ) :
    ∃ p : SpherePt d, TauCeti.sphereDist p x₀ < δ ∧
      ∀ i ∈ I, ⟪(p : EucSpace (d + 1)), (u i : EucSpace (d + 1))⟫ ≠ c i := by
  classical
  let W : Submodule ℝ (EucSpace (d + 1)) := (ℝ ∙ (x₀ : EucSpace (d + 1)))ᗮ
  have hfr_W : Module.finrank ℝ W = d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x₀ : EucSpace (d + 1)))
    have hspan1 : Module.finrank ℝ (ℝ ∙ (x₀ : EucSpace (d + 1))) = 1 :=
      finrank_span_singleton (norm_ne_zero_iff.mp (by rw [norm_coe_spherePt]; exact one_ne_zero))
    have heuc : Module.finrank ℝ (EucSpace (d + 1)) = d + 1 := finrank_euclideanSpace_fin
    dsimp only [W]
    omega
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  let r₀ : ℝ := δ / (2 * Real.pi)
  have hr₀_pos : 0 < r₀ := div_pos hδ (mul_pos zero_lt_two Real.pi_pos)
  have hind : ∀ J : Finset ι, ∃ c' : W, ∃ ρ' : ℝ,
      0 < ρ' ∧ Metric.ball c' ρ' ⊆ Metric.ball 0 r₀ ∧
      ∀ i ∈ J, ∀ y ∈ Metric.ball c' ρ',
        ⟪(localStereo x₀ y : EucSpace (d + 1)), (u i : EucSpace (d + 1))⟫ ≠ c i := by
    intro J
    refine Finset.induction_on J ?_ ?_
    · exact ⟨0, r₀, hr₀_pos, Set.Subset.rfl, by simp⟩
    · intro j J' _ ⟨c₁, ρ₁, hρ₁_pos, hsub₁, havoid₁⟩
      let α : ℝ := -⟪(x₀ : EucSpace (d + 1)), (u j : EucSpace (d + 1))⟫ - c j
      let γ : ℝ := ⟪(x₀ : EucSpace (d + 1)), (u j : EucSpace (d + 1))⟫ - c j
      let b : W := ⟨W.starProjection (u j : EucSpace (d + 1)),
        Submodule.starProjection_apply_mem W _⟩
      have hne_coeff : ¬(α = 0 ∧ b = 0 ∧ γ = 0) := by
        rintro ⟨hα0, hb0, hγ0⟩
        have hx₀u : ⟪(x₀ : EucSpace (d + 1)), (u j : EucSpace (d + 1))⟫ = 0 := by
          dsimp [α, γ] at hα0 hγ0; linarith
        have huj_W : (u j : EucSpace (d + 1)) ∈ W :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx₀u
        have hb_coe : (b : EucSpace (d + 1)) = (u j : EucSpace (d + 1)) :=
          Submodule.starProjection_eq_self_iff.mpr huj_W
        have hn := congr_arg norm hb_coe
        simp [hb0] at hn
      obtain ⟨c₂, ρ₂, hρ₂_pos, hsub₂, hquad₂⟩ :=
        exists_ball_subset_quadric_ne_zero hρ₁_pos hne_coeff
      refine ⟨c₂, ρ₂, hρ₂_pos, hsub₂.trans hsub₁, fun i hi y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hiJ'
      · intro heq
        have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
        have hby : ⟪(y : EucSpace (d + 1)), (u i : EucSpace (d + 1))⟫ = ⟪b, y⟫ := by
          have h0 : ⟪(u i : EucSpace (d + 1)) - (b : EucSpace (d + 1)),
              (y : EucSpace (d + 1))⟫ = 0 :=
            Submodule.starProjection_inner_eq_zero (u i : EucSpace (d + 1)) (y : EucSpace (d + 1))
              y.2
          rw [inner_sub_left, sub_eq_zero] at h0
          rw [real_inner_comm]
          exact h0
        have hq0 : α * ‖y‖ ^ 2 + 2 * ⟪b, y⟫ + γ = 0 := by
          simp only [localStereo, inner_smul_left, inner_add_left, RCLike.conj_to_real] at heq
          rw [hby] at heq
          have hm := (inv_mul_eq_iff_eq_mul₀ hpos.ne').mp heq
          calc
            α * ‖y‖ ^ 2 + 2 * ⟪b, y⟫ + γ
                = (1 - ‖y‖ ^ 2) * ⟪(x₀ : EucSpace (d + 1)), (u i : EucSpace (d + 1))⟫ +
                    2 * ⟪b, y⟫ - (1 + ‖y‖ ^ 2) * c i := by
                  dsimp [α, γ]; ring
            _ = 0 := sub_eq_zero.mpr hm
        exact hquad₂ y hy hq0
      · exact havoid₁ i hiJ' y (hsub₂ hy)
  obtain ⟨c_end, ρ_end, hρ_end_pos, hsub_end, havoid_end⟩ := hind I
  have hc_mem : c_end ∈ Metric.ball (0 : W) r₀ := hsub_end (Metric.mem_ball_self hρ_end_pos)
  have hc_norm : ‖c_end‖ < r₀ := by simpa [Metric.mem_ball] using hc_mem
  refine ⟨localStereo x₀ c_end, ?_, fun i hi ↦
    havoid_end i hi c_end (Metric.mem_ball_self hρ_end_pos)⟩
  calc
    TauCeti.sphereDist (localStereo x₀ c_end) x₀ ≤ Real.pi * ‖c_end‖ :=
      sphereDist_localStereo_le x₀ c_end
    _ < Real.pi * r₀ := mul_lt_mul_of_pos_left hc_norm Real.pi_pos
    _ = δ / 2 := by dsimp [r₀]; field_simp [Real.pi_pos.ne']
    _ < δ := half_lt_self hδ

/-- Affine $(d + 2)$-independence in $\mathbb{R}^{d+1}$ implies `InSphericalGeneralPosition` on
$S^d$. -/
private theorem inSphericalGeneralPosition_of_forall_card_le_affineIndependent {d : ℕ}
    {Y : Finset (SpherePt d)}
    (hY : ∀ T ⊆ Y, T.card ≤ d + 2 →
      AffineIndependent ℝ (fun x : T ↦ (x.1 : EucSpace (d + 1)))) :
    InSphericalGeneralPosition (Y : Set (SpherePt d)) := by
  rw [inSphericalGeneralPosition_iff]
  intro u r _ _ S hSY hdist
  by_contra! hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (by omega : d + 2 ≤ S.card)
  have hTY : T ⊆ Y := hTS.trans (Finset.coe_subset.mp hSY)
  have haff : AffineIndependent ℝ (fun x : T ↦ (x.1 : EucSpace (d + 1))) :=
    hY T hTY hTcard.le
  have hrng : Set.range (fun x : T ↦ (x.1 : EucSpace (d + 1))) =
      Subtype.val '' (T : Set (SpherePt d)) := by ext z; simp
  have hfr_T : Module.finrank ℝ (vectorSpan ℝ (Subtype.val '' (T : Set (SpherePt d)))) = d + 1 := by
    have h1 := haff.finrank_vectorSpan (Fintype.card_coe T ▸ hTcard)
    rwa [hrng] at h1
  have hsub_orth : vectorSpan ℝ (Subtype.val '' (T : Set (SpherePt d))) ≤
      (ℝ ∙ (u : EucSpace (d + 1)))ᗮ := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    change (x : EucSpace (d + 1)) - (y : EucSpace (d + 1)) ∈ (ℝ ∙ (u : EucSpace (d + 1)))ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      ← TauCeti.cos_sphereDist u x, hdist x (hTS hx), ← TauCeti.cos_sphereDist u y,
      hdist y (hTS hy), sub_self]
  have hfr_orth : Module.finrank ℝ (ℝ ∙ (u : EucSpace (d + 1)))ᗮ = d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : EucSpace (d + 1)))
    have hspan1 : Module.finrank ℝ (ℝ ∙ (u : EucSpace (d + 1))) = 1 :=
      finrank_span_singleton (norm_ne_zero_iff.mp (by rw [norm_coe_spherePt]; exact one_ne_zero))
    rw [hspan1, finrank_euclideanSpace_fin] at hsum
    omega
  have hle := Submodule.finrank_mono hsub_orth
  omega

/-- General-position approximation on $S^d$ ($d \ge 1$): for any finite $X \subset S^d$ and any
$\varepsilon > 0$, there exists $X' \subset S^d$ in spherical general position with
$|X'| = |X|$, every point of $X$ within geodesic distance $< \varepsilon$ of a point of $X'$, and
(when $X$ is nonempty) $\mathrm{cov\,rad}(X') \le \mathrm{cov\,rad}(X) + \varepsilon$. -/
theorem exists_inSphericalGeneralPosition_approx {d : ℕ} (hd : 1 ≤ d)
    (X : Finset (SpherePt d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ X' : Finset (SpherePt d),
      X'.card = X.card ∧
      InSphericalGeneralPosition (X' : Set (SpherePt d)) ∧
      (∀ x ∈ X, ∃ x' ∈ X', TauCeti.sphereDist x x' < ε) ∧
      (X.Nonempty → sphericalCoveringRadius X' ≤ sphericalCoveringRadius X + ε) := by
  classical
  suffices hstep : ∀ S : Finset (SpherePt d),
      ∃ Y : Finset (SpherePt d),
        Y.card = S.card ∧
        (∀ T ⊆ Y, T.card ≤ d + 2 →
          AffineIndependent ℝ (fun x : T ↦ (x.1 : EucSpace (d + 1)))) ∧
        (∀ x ∈ S, ∃ y ∈ Y, TauCeti.sphereDist x y < ε) by
    obtain ⟨X', hcard, haff_all, hclose⟩ := hstep X
    refine ⟨X', hcard, inSphericalGeneralPosition_of_forall_card_le_affineIndependent haff_all,
      hclose, fun hXne ↦ ?_⟩
    have hX'ne : X'.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hXne)
    rw [sphericalCoveringRadius_le_iff hX'ne]
    intro z
    obtain ⟨x, hx, hxz⟩ := exists_mem_sphereDist_le_sphericalCoveringRadius hXne z
    obtain ⟨x', hx', hxx'⟩ := hclose x hx
    refine ⟨x', hx', ?_⟩
    calc
      TauCeti.sphereDist x' z ≤ TauCeti.sphereDist x' x + TauCeti.sphereDist x z :=
        sphereDist_triangle x' x z
      _ = TauCeti.sphereDist x x' + TauCeti.sphereDist x z := by rw [TauCeti.sphereDist_symm x' x]
      _ ≤ ε + sphericalCoveringRadius X := add_le_add hxx'.le hxz
      _ = sphericalCoveringRadius X + ε := add_comm _ _
  intro S
  refine Finset.induction_on S ?_ ?_
  · refine ⟨∅, rfl, fun T hT _ ↦ ?_, by simp⟩
    rw [Finset.subset_empty.mp hT]
    exact affineIndependent_of_subsingleton ℝ _
  · intro x₀ S₀ hx₀S₀ ⟨Y₀, hcard₀, haff₀, hclose₀⟩
    let B : Finset (Finset (SpherePt d)) :=
      Y₀.powerset.filter fun A ↦ A.Nonempty ∧ A.card ≤ d + 1
    have hnormal : ∀ A : B, ∃ u : SpherePt d, ∃ c : ℝ,
        ∀ z ∈ affineSpan ℝ (Subtype.val '' (A.1 : Set (SpherePt d))),
          ⟪z, (u : EucSpace (d + 1))⟫ = c := by
      intro ⟨A, hAB⟩
      have hAne_A : A.Nonempty := (Finset.mem_filter.mp hAB).2.1
      have hAcard : A.card ≤ d + 1 := (Finset.mem_filter.mp hAB).2.2
      obtain ⟨a₀, ha₀⟩ := (Finset.mem_filter.mp hAB).2.1
      let U := vectorSpan ℝ (Subtype.val '' (A : Set (SpherePt d)))
      have hU_lt : Module.finrank ℝ U < d + 1 := by
        have hAY₀ : A ⊆ Y₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hAB).1
        have hAaff : AffineIndependent ℝ (fun x : A ↦ (x.1 : EucSpace (d + 1))) :=
          haff₀ A hAY₀ (Nat.le_succ_of_le hAcard)
        have hrng : Set.range (fun x : A ↦ (x.1 : EucSpace (d + 1))) =
            Subtype.val '' (A : Set (SpherePt d)) := by ext z; simp
        have hfr : Module.finrank ℝ (vectorSpan ℝ (Set.range fun x : A ↦
            (x.1 : EucSpace (d + 1)))) = A.card - 1 := by
          have hAc_pos : 0 < A.card := Finset.card_pos.mpr hAne_A
          have hfc : Fintype.card A = (A.card - 1) + 1 := by
            rw [Fintype.card_coe]; exact (Nat.sub_add_cancel hAc_pos).symm
          exact hAaff.finrank_vectorSpan hfc
        rw [hrng] at hfr
        have hU_le : Module.finrank ℝ U ≤ d := by
          change Module.finrank ℝ (vectorSpan ℝ (Subtype.val '' (A : Set (SpherePt d)))) ≤ d
          rw [hfr]
          exact Nat.sub_le_of_le_add (by omega)
        exact Nat.lt_succ_of_le hU_le
      have hU_ne_top : U ≠ ⊤ := by
        intro htop; rw [htop, finrank_top, finrank_euclideanSpace_fin] at hU_lt; omega
      have hU_orth_ne : Uᗮ ≠ ⊥ := fun hbot ↦ hU_ne_top (Submodule.orthogonal_eq_bot_iff.mp hbot)
      obtain ⟨w₀, hw₀U, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_orth_ne
      let uA : SpherePt d := radialProjSphere w₀ hw₀_ne
      refine ⟨uA, ⟪(a₀ : EucSpace (d + 1)), (uA : EucSpace (d + 1))⟫, fun z hz ↦ ?_⟩
      have hdiff_U : z -ᵥ (a₀ : EucSpace (d + 1)) ∈ U := by
        change z -ᵥ (a₀ : EucSpace (d + 1)) ∈ vectorSpan ℝ (Subtype.val '' (A : Set (SpherePt d)))
        rw [← direction_affineSpan ℝ (Subtype.val '' (A : Set (SpherePt d)))]
        exact AffineSubspace.vsub_mem_direction hz (mem_affineSpan ℝ ⟨a₀, ha₀, rfl⟩)
      have horth0 : ⟪z - (a₀ : EucSpace (d + 1)), w₀⟫ = 0 := hw₀U _ hdiff_U
      have horth_uA : ⟪z - (a₀ : EucSpace (d + 1)), (uA : EucSpace (d + 1))⟫ = 0 := by
        simp [uA, coe_radialProjSphere, radialProj_apply, inner_smul_right, horth0]
      rwa [inner_sub_left, sub_eq_zero] at horth_uA
    choose uB cB hB_eq using hnormal
    let idx := SpherePt d ⊕ B
    let I : Finset idx := (Y₀.map Function.Embedding.inl) ∪ (Finset.univ.map Function.Embedding.inr)
    let u_all : idx → SpherePt d := Sum.elim id uB
    let c_all : idx → ℝ := Sum.elim (fun _ ↦ 1) cB
    obtain ⟨p, hp_dist, hp_avoid⟩ :=
      exists_mem_sphereBall_forall_inner_ne hd x₀ hε I u_all c_all
    have hp_not_Y₀ : p ∉ Y₀ := by
      intro hpY₀
      have hmemI : Sum.inl p ∈ I :=
        Finset.mem_union_left _ (Finset.mem_map.mpr ⟨p, hpY₀, rfl⟩)
      exact hp_avoid (Sum.inl p) hmemI (inner_coe_spherePt_self p)
    have hp_not_aff : ∀ A ⊆ Y₀, A.card ≤ d + 1 →
        (p : EucSpace (d + 1)) ∉ affineSpan ℝ (Subtype.val '' (A : Set (SpherePt d))) := by
      intro A hAY₀ hAcard hp_aff
      by_cases hAne : A.Nonempty
      · have hAB : A ∈ B :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAY₀, hAne, hAcard⟩
        have hmemI : Sum.inr ⟨A, hAB⟩ ∈ I :=
          Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨A, hAB⟩, Finset.mem_univ _, rfl⟩)
        exact hp_avoid (Sum.inr ⟨A, hAB⟩) hmemI (hB_eq ⟨A, hAB⟩ _ hp_aff)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.coe_empty, Set.image_empty,
          (affineSpan_eq_bot ℝ).mpr rfl] at hp_aff
        exact hp_aff
    refine ⟨insert p Y₀, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hp_not_Y₀, Finset.card_insert_of_notMem hx₀S₀, hcard₀]
    · intro T hT hTcard
      by_cases hpT : p ∈ T
      · let A := T.erase p
        have hAY₀ : A ⊆ Y₀ := by
          intro x hx
          obtain ⟨hxp, hxT⟩ := Finset.mem_erase.mp hx
          exact (Finset.mem_insert.mp (hT hxT)).resolve_left hxp
        have hAcard : A.card ≤ d + 1 := by
          have hlt := Finset.card_erase_lt_of_mem hpT
          have hTle : T.card ≤ d + 2 := hTcard
          change (T.erase p).card ≤ d + 1
          omega
        have hAaff : AffineIndependent ℝ (fun x : A ↦ (x.1 : EucSpace (d + 1))) :=
          haff₀ A hAY₀ (Nat.le_succ_of_le hAcard)
        have hA_on : AffineIndepOn ℝ (Subtype.val : SpherePt d → EucSpace (d + 1))
            (A : Set (SpherePt d)) := hAaff
        have hins := hA_on.insert (hp_not_aff A hAY₀ hAcard)
        have hset : insert p (A : Set (SpherePt d)) = (T : Set (SpherePt d)) := by
          rw [← Finset.coe_insert, Finset.insert_erase hpT]
        rw [hset] at hins
        exact hins
      · have hTY₀ : T ⊆ Y₀ := fun x hx ↦
          (Finset.mem_insert.mp (hT hx)).resolve_left (fun hxp ↦ hpT (hxp ▸ hx))
        exact haff₀ T hTY₀ hTcard
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS₀
      · refine ⟨p, Finset.mem_insert_self p Y₀, ?_⟩
        rwa [TauCeti.sphereDist_symm]
      · obtain ⟨y, hyY₀, hxy⟩ := hclose₀ x hxS₀
        exact ⟨y, Finset.mem_insert_of_mem hyY₀, hxy⟩


end Papers.arxiv_2606_25854
