module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Grundbacher, Tomasz Kobos,
   "John-type decompositions for affinely-optimal positions of convex bodies", arXiv:2602.14847
   (v1), https://arxiv.org/abs/2602.14847. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.SmoothBody
public import Papers.arxiv_2602_14847.Defs

import Papers.arxiv_2602_14847.BanachMazur
import Papers.arxiv_2602_14847.EuclideanCharacterization
import Papers.arxiv_2602_14847.GeneralDecomp
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Diameter-Inradius Ratio Minimization and Ellipsoid Converse

Formalization of Section 3 Corollary 3 of
*John-type decompositions for affinely-optimal positions of convex bodies* (`arXiv:2602.14847v1`),
characterizing affine positions of a convex body `K` that minimize the relative diameter-inradius
ratio `D(K, L) / r(K, L)` with respect to an origin-symmetric convex body `L`, proved under
standard Lean axioms.

## Main declarations

- **Origin-symmetry interior & relative diameter API**:
  `zero_mem_interior_of_isOriginSymmetric`, `exists_mem_gauge_eq_diameterWrt`,
  `gauge_sub_le_diameterWrt`, `diameterWrt_pos`, `diameterWrt_le_iff_differenceBody_subset`,
  `differenceBody_subset_diameterWrt`, `diameterWrt_eq_sInf_smul`.
- **Relative inradius API**: `le_inradiusWrt_of_vadd_smul_subset`, `inradiusWrt_pos`,
  `exists_vadd_smul_subset_inradiusWrt`.
- **Affinely-optimal chain & contact-pair / diameter-triple bridges**:
  `isAffinelyOptimal_diameterInradius_chain_iff`, `exists_isDiameterTriple_of_isContactPair`,
  `isContactPair_of_isDiameterTriple`.
- **Section 3 Corollary 3 & ellipsoid converse**: `cor_diameter_inradius_ratio`,
  `cor_diameter_inradius_ratio_ellipsoid_iff`.

## Source correspondence

Compiled source (`arXiv:2602.14847v1`):
`John-TypeDecompositionsForAffinely-OptimalPositionsOfConvexBodies.tex`.
- Relative diameter and inradius definitions (L1091–1113): `diameterWrt_pos`,
  `exists_mem_gauge_eq_diameterWrt`, `diameterWrt_le_iff_differenceBody_subset`,
  `inradiusWrt_pos`, `exists_vadd_smul_subset_inradiusWrt`.
- Containment-chain equivalence (L1143–1177): `isAffinelyOptimal_diameterInradius_chain_iff`.
- Contact-pair / diameter-triple correspondence (L1181):
  `exists_isDiameterTriple_of_isContactPair`, `isContactPair_of_isDiameterTriple`.
- Section 3 Corollary 3 and ellipsoid converse (L1116–1140, L1178–1187):
  `cor_diameter_inradius_ratio`, `cor_diameter_inradius_ratio_ellipsoid_iff`.
-/

public section

open Filter InnerProductSpace Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_14847

/-! ### 1. Origin-Symmetry Interior, Relative Diameter, and Relative Inradius -/

section DiameterInradiusAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An origin-symmetric convex body contains the origin in its interior. -/
theorem zero_mem_interior_of_isOriginSymmetric {L : Set E} (hL : Convex.IsConvexBody L)
    (hL_sym : hL.toConvexBody.IsOriginSymmetric) : (0 : E) ∈ interior L :=
  hL_sym.zero_mem_interior hL.nonempty_interior

private lemma gauge_le_iff_mem_smul_of_nonneg {L : Set E} (hL : Convex.IsConvexBody L)
    (h0L : (0 : E) ∈ interior L) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : E} :
    gauge L x ≤ ρ ↔ x ∈ ρ • L := by
  rcases hρ.eq_or_lt with rfl | hpos
  · have h0_mem : (0 : E) ∈ L := interior_subset h0L
    have hsmul : (0 : ℝ) • L = {0} := by
      ext z
      simp only [Set.mem_smul_set, zero_smul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hw⟩ ↦ hw.symm, fun hz ↦ ⟨0, h0_mem, hz.symm⟩⟩
    rw [hsmul, Set.mem_singleton_iff]
    constructor
    · intro hle
      by_contra hne
      have hpos_g : 0 < gauge L x :=
        (hL.toConvexBody.gauge_pos_iff (hL.coe_toConvexBody.symm ▸ h0L)).mpr hne
      linarith
    · rintro rfl
      simp
  · exact hL.toConvexBody.gauge_le_iff_mem_smul (hL.coe_toConvexBody.symm ▸ h0L) hpos

private lemma continuous_gauge_of_body {L : Set E} (hL : Convex.IsConvexBody L)
    (h0L : (0 : E) ∈ interior L) : Continuous (gauge L) :=
  continuous_gauge hL.convex (mem_interior_iff_mem_nhds.mp h0L)

/-- The relative diameter `diameterWrt K L` is attained by a pair of points `x, y ∈ K`. -/
theorem exists_mem_gauge_eq_diameterWrt {K L : Set E} (hK : Convex.IsConvexBody K)
    (hL : Convex.IsConvexBody L) (hL_sym : hL.toConvexBody.IsOriginSymmetric) :
    ∃ x ∈ K, ∃ y ∈ K, gauge L (x - y) = diameterWrt K L := by
  have h0L := zero_mem_interior_of_isOriginSymmetric hL hL_sym
  let f : E × E → ℝ := fun p ↦ gauge L (p.1 - p.2)
  have hf : Continuous f :=
    (continuous_gauge_of_body hL h0L).comp (continuous_fst.sub continuous_snd)
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ :=
    (hK.isCompact.prod hK.isCompact).exists_isMaxOn (hK.nonempty.prod hK.nonempty) hf.continuousOn
  have hgreat : IsGreatest (f '' (K ×ˢ K)) (f (x, y)) :=
    ⟨⟨(x, y), hxy, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩
  exact ⟨x, hxy.1, y, hxy.2, by rw [diameterWrt_def]; exact hgreat.csSup_eq.symm⟩

/-- For any `x, y ∈ K`, `gauge L (x - y) ≤ diameterWrt K L`. -/
theorem gauge_sub_le_diameterWrt {K L : Set E} (hK : Convex.IsConvexBody K)
    (hL : Convex.IsConvexBody L) (hL_sym : hL.toConvexBody.IsOriginSymmetric)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    gauge L (x - y) ≤ diameterWrt K L := by
  have h0L := zero_mem_interior_of_isOriginSymmetric hL hL_sym
  let f : E × E → ℝ := fun p ↦ gauge L (p.1 - p.2)
  have hf : Continuous f :=
    (continuous_gauge_of_body hL h0L).comp (continuous_fst.sub continuous_snd)
  have hbdd : BddAbove (f '' (K ×ˢ K)) :=
    ((hK.isCompact.prod hK.isCompact).image hf).bddAbove
  rw [diameterWrt_def]
  exact le_csSup hbdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- In a nontrivial space, the relative diameter `diameterWrt K L` of convex bodies `K, L` with `L`
origin-symmetric is strictly positive. -/
theorem diameterWrt_pos [Nontrivial E] {K L : Set E} (hK : Convex.IsConvexBody K)
    (hL : Convex.IsConvexBody L) (hL_sym : hL.toConvexBody.IsOriginSymmetric) :
    0 < diameterWrt K L := by
  have h0L := zero_mem_interior_of_isOriginSymmetric hL hL_sym
  obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let t : ℝ := δ / (2 * ‖u‖)
  have ht : 0 < t := div_pos hδ (mul_pos two_pos hu_pos)
  have hpu : p₀ + t • u ∈ K := interior_subset <| hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have hcalc : t * ‖u‖ = δ / 2 := by dsimp [t]; field_simp [hu_pos.ne']
    rw [hcalc]
    exact half_lt_self hδ
  have hpos : 0 < gauge L ((p₀ + t • u) - p₀) := by
    refine (hL.toConvexBody.gauge_pos_iff (hL.coe_toConvexBody.symm ▸ h0L)).mpr ?_
    rw [add_sub_cancel_left]
    exact smul_ne_zero ht.ne' hu
  exact hpos.trans_le (gauge_sub_le_diameterWrt hK hL hL_sym hpu (interior_subset hp₀))

/-- For `0 ≤ ρ`, `diameterWrt K L ≤ ρ` if and only if the difference body `K - K` is contained in
`ρ • L`. -/
theorem diameterWrt_le_iff_differenceBody_subset {K L : Set E} (hK : Convex.IsConvexBody K)
    (hL : Convex.IsConvexBody L) (hL_sym : hL.toConvexBody.IsOriginSymmetric)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    diameterWrt K L ≤ ρ ↔ K - K ⊆ ρ • L := by
  have h0L := zero_mem_interior_of_isOriginSymmetric hL hL_sym
  constructor
  · intro hle z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact (gauge_le_iff_mem_smul_of_nonneg hL h0L hρ).mp
      ((gauge_sub_le_diameterWrt hK hL hL_sym hx hy).trans hle)
  · intro hsub
    obtain ⟨x, hx, y, hy, hEq⟩ := exists_mem_gauge_eq_diameterWrt hK hL hL_sym
    rw [← hEq]
    exact (gauge_le_iff_mem_smul_of_nonneg hL h0L hρ).mpr (hsub (Set.sub_mem_sub hx hy))

/-- The difference body `K - K` is contained in `diameterWrt K L • L`. -/
theorem differenceBody_subset_diameterWrt {K L : Set E} (hK : Convex.IsConvexBody K)
    (hL : Convex.IsConvexBody L) (hL_sym : hL.toConvexBody.IsOriginSymmetric) :
    K - K ⊆ diameterWrt K L • L := by
  obtain ⟨x, hx⟩ := hK.nonempty
  have hnn : 0 ≤ diameterWrt K L := by
    have h0 := gauge_sub_le_diameterWrt hK hL hL_sym hx hx
    simpa using h0
  exact (diameterWrt_le_iff_differenceBody_subset hK hL hL_sym hnn).mp le_rfl

/-- Variational formula `D(K, L) = inf { ρ ≥ 0 : K - K ⊆ ρ • L }`. -/
theorem diameterWrt_eq_sInf_smul {K L : Set E} (hK : Convex.IsConvexBody K)
    (hL : Convex.IsConvexBody L) (hL_sym : hL.toConvexBody.IsOriginSymmetric) :
    diameterWrt K L = sInf {ρ : ℝ | 0 ≤ ρ ∧ K - K ⊆ ρ • L} := by
  obtain ⟨x, hx⟩ := hK.nonempty
  have hnn : 0 ≤ diameterWrt K L := by
    have h0 := gauge_sub_le_diameterWrt hK hL hL_sym hx hx
    simpa using h0
  have hmem : diameterWrt K L ∈ {ρ : ℝ | 0 ≤ ρ ∧ K - K ⊆ ρ • L} :=
    ⟨hnn, differenceBody_subset_diameterWrt hK hL hL_sym⟩
  refine le_antisymm (le_csInf ⟨_, hmem⟩ ?_) (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem)
  rintro ρ ⟨hρ, hsub⟩
  exact (diameterWrt_le_iff_differenceBody_subset hK hL hL_sym hρ).mpr hsub

private lemma inradius_set_bddAbove [Nontrivial E] {K L : Set E}
    (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L) :
    BddAbove {ρ : ℝ | 0 ≤ ρ ∧ ∃ c : E, c +ᵥ (ρ • L) ⊆ K} := by
  obtain ⟨q₀, hq₀⟩ := hL.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq₀)
  obtain ⟨u, hu⟩ := exists_norm_eq (E := E) (half_pos hε).le
  have hq_mem : q₀ ∈ L := interior_subset hq₀
  have hqu_mem : q₀ + u ∈ L := hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hu]
    exact half_lt_self hε
  obtain ⟨R₀, hR₀, hK_bd⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨2 * R₀ / (ε / 2), ?_⟩
  rintro ρ ⟨hρ, c, hsub⟩
  have hm₁ : c + ρ • q₀ ∈ K := hsub ⟨ρ • q₀, ⟨q₀, hq_mem, rfl⟩, rfl⟩
  have hm₂ : c + ρ • (q₀ + u) ∈ K := hsub ⟨ρ • (q₀ + u), ⟨q₀ + u, hqu_mem, rfl⟩, rfl⟩
  have hdiff : (c + ρ • (q₀ + u)) - (c + ρ • q₀) = ρ • u := by
    rw [smul_add]; abel
  have hle : ρ * (ε / 2) ≤ 2 * R₀ := by
    calc ρ * (ε / 2) = ‖ρ • u‖ := by rw [norm_smul, Real.norm_of_nonneg hρ, hu]
      _ = ‖(c + ρ • (q₀ + u)) - (c + ρ • q₀)‖ := by rw [hdiff]
      _ ≤ ‖c + ρ • (q₀ + u)‖ + ‖c + ρ • q₀‖ := norm_sub_le _ _
      _ ≤ R₀ + R₀ := add_le_add (hK_bd _ hm₂) (hK_bd _ hm₁)
      _ = 2 * R₀ := by ring
  exact (le_div_iff₀ (half_pos hε)).mpr hle

/-- If `0 ≤ ρ` and `c +ᵥ (ρ • L) ⊆ K`, then `ρ ≤ inradiusWrt K L`. -/
theorem le_inradiusWrt_of_vadd_smul_subset [Nontrivial E] {K L : Set E}
    (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L) {c : E} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hsub : c +ᵥ (ρ • L) ⊆ K) :
    ρ ≤ inradiusWrt K L := by
  rw [inradiusWrt_def]
  exact le_csSup (inradius_set_bddAbove hK hL) ⟨hρ, c, hsub⟩

/-- In a nontrivial space, the relative inradius `inradiusWrt K L` of convex bodies `K, L` is
strictly positive. -/
theorem inradiusWrt_pos [Nontrivial E] {K L : Set E} (hK : Convex.IsConvexBody K)
    (hL : Convex.IsConvexBody L) :
    0 < inradiusWrt K L := by
  obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  obtain ⟨M, hM, hL_bd⟩ := hL.isBounded.exists_pos_norm_le
  let ρ : ℝ := (δ / 2) / M
  have hρ : 0 < ρ := div_pos (half_pos hδ) hM
  have hsub : p₀ +ᵥ (ρ • L) ⊆ K := by
    rintro _ ⟨_, ⟨y, hyL, rfl⟩, rfl⟩
    refine interior_subset (hball ?_)
    rw [mem_ball, dist_eq_norm]
    change ‖(p₀ + ρ • y) - p₀‖ < δ
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    calc ρ * ‖y‖ ≤ ρ * M := mul_le_mul_of_nonneg_left (hL_bd y hyL) hρ.le
      _ = δ / 2 := by dsimp [ρ]; field_simp [hM.ne']
      _ < δ := half_lt_self hδ
  exact hρ.trans_le (le_inradiusWrt_of_vadd_smul_subset hK hL hρ.le hsub)

/-- In finite dimensions, the relative inradius `inradiusWrt K L` is attained by some translation
vector `c : E` with `c +ᵥ (inradiusWrt K L • L) ⊆ K`. -/
theorem exists_vadd_smul_subset_inradiusWrt [FiniteDimensional ℝ E] [Nontrivial E]
    {K L : Set E} (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L) :
    ∃ c : E, c +ᵥ (inradiusWrt K L • L) ⊆ K := by
  let S : Set ℝ := {ρ : ℝ | 0 ≤ ρ ∧ ∃ c : E, c +ᵥ (ρ • L) ⊆ K}
  have hr_pos : 0 < inradiusWrt K L := inradiusWrt_pos hK hL
  have hS_ne : S.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
    exact ⟨0, le_rfl, p₀, by rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; simpa using interior_subset hp₀⟩
  have happrox : ∀ k : ℕ, ∃ ρ ∈ S, inradiusWrt K L - 1 / ((k : ℝ) + 1) < ρ := fun k ↦
    exists_lt_of_lt_csSup hS_ne (by
      rw [← inradiusWrt_def]
      exact sub_lt_self (inradiusWrt K L) (by positivity))
  choose ρ hρ_mem hρ_lt using happrox
  have hρ_le (k : ℕ) : ρ k ≤ inradiusWrt K L :=
    let ⟨c', hc'⟩ := (hρ_mem k).2
    le_inradiusWrt_of_vadd_smul_subset hK hL (hρ_mem k).1 hc'
  have hρ_tend : Tendsto ρ atTop (𝓝 (inradiusWrt K L)) := by
    have hlow : Tendsto (fun k : ℕ ↦ inradiusWrt K L - 1 / ((k : ℝ) + 1)) atTop
        (𝓝 (inradiusWrt K L)) := by
      simpa using (tendsto_const_nhds (x := inradiusWrt K L)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) _ _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun k ↦ (hρ_lt k).le) hρ_le
  choose c hc_sub using fun k ↦ (hρ_mem k).2
  obtain ⟨q₀, hq₀⟩ := hL.nonempty
  obtain ⟨R₀, hR₀, hK_bd⟩ := hK.isBounded.exists_pos_norm_le
  let B : ℝ := R₀ + inradiusWrt K L * ‖q₀‖
  have hc_bd (k : ℕ) : c k ∈ closedBall (0 : E) B := by
    rw [mem_closedBall_zero_iff]
    have hmem : c k + ρ k • q₀ ∈ K := hc_sub k ⟨ρ k • q₀, ⟨q₀, hq₀, rfl⟩, rfl⟩
    calc ‖c k‖ = ‖(c k + ρ k • q₀) - ρ k • q₀‖ := by simp
      _ ≤ ‖c k + ρ k • q₀‖ + ‖ρ k • q₀‖ := norm_sub_le _ _
      _ ≤ R₀ + (ρ k * ‖q₀‖) := by
          rw [norm_smul, Real.norm_of_nonneg (hρ_mem k).1]
          exact add_le_add (hK_bd _ hmem) le_rfl
      _ ≤ R₀ + inradiusWrt K L * ‖q₀‖ := by gcongr; exact hρ_le k
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨c_lim, -, φ, hφ_mono, hc_tend⟩ := (isCompact_closedBall (0 : E) B).tendsto_subseq hc_bd
  refine ⟨c_lim, ?_⟩
  rintro _ ⟨_, ⟨y, hyL, rfl⟩, rfl⟩
  have hlim : Tendsto (fun k ↦ c (φ k) + ρ (φ k) • y) atTop
      (𝓝 (c_lim + inradiusWrt K L • y)) :=
    hc_tend.add ((hρ_tend.comp hφ_mono.tendsto_atTop).smul tendsto_const_nhds)
  have hev : ∀ k : ℕ, c (φ k) + ρ (φ k) • y ∈ K := fun k ↦
    hc_sub (φ k) ⟨ρ (φ k) • y, ⟨y, hyL, rfl⟩, rfl⟩
  exact hK.isClosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hev)

end DiameterInradiusAPI

/-! ### 2. Affinely-Optimal Chain Equivalence and Contact-Pair / Diameter-Triple Bridges -/

section Bridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma subset_of_vadd_subset_of_symmetric {S₁ S₂ : Set E}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂) (hS₂_conv : Convex ℝ S₂) {c : E}
    (hsub : c +ᵥ S₁ ⊆ S₂) : S₁ ⊆ S₂ := by
  intro z hz
  have h1 : c + z ∈ S₂ := hsub ⟨z, hz, rfl⟩
  have hneg_z : -z ∈ S₁ := by rw [← hS₁]; exact Set.neg_mem_neg.mpr hz
  have h2 : -(c - z) ∈ S₂ := by
    rw [← hS₂]
    exact Set.neg_mem_neg.mpr (hsub ⟨-z, hneg_z, by simp [vadd_eq_add, sub_eq_add_neg]⟩)
  have hmid : (1 / 2 : ℝ) • (c + z) + (1 / 2 : ℝ) • (-(c - z)) ∈ S₂ :=
    hS₂_conv h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • (c + z) + (1 / 2 : ℝ) • (-(c - z)) = z := by module
  rwa [heq] at hmid

private lemma neg_smul_sub_self_eq (K : Set E) (r : ℝ) : -(r • (K - K)) = r • (K - K) := by
  ext z
  simp only [Set.mem_neg, Set.mem_smul_set, Set.mem_sub]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩
    refine ⟨y - x, ⟨y, hy, x, hx, rfl⟩, ?_⟩
    rw [← neg_neg z, ← h, ← smul_neg, neg_sub]
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨y - x, ⟨y, hy, x, hx, rfl⟩, ?_⟩
    rw [← smul_neg, neg_sub]

private lemma linearEquiv_image_sub (A : E ≃ₗ[ℝ] E) (K L : Set E) :
    (A : E → E) '' (K - L) = (A : E → E) '' K - (A : E → E) '' L := by
  ext z
  simp only [Set.mem_image, Set.mem_sub]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨A x, ⟨x, hx, rfl⟩, A y, ⟨y, hy, rfl⟩, (map_sub A x y).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, map_sub A x y⟩

private lemma linearEquiv_image_smul' (A : E ≃ₗ[ℝ] E) (r : ℝ) (S : Set E) :
    (A : E → E) '' (r • S) = r • ((A : E → E) '' S) := by
  ext z
  simp only [Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨A x, ⟨x, hx, rfl⟩, (map_smul A r x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨r • x, ⟨x, hx, rfl⟩, map_smul A r x⟩

private lemma image_symm_subset_iff_subset_image {A : E ≃ₗ[ℝ] E} {S₁ S₂ : Set E} :
    (A.symm : E → E) '' S₁ ⊆ S₂ ↔ S₁ ⊆ (A : E → E) '' S₂ := by
  constructor
  · intro h x hx; exact ⟨A.symm x, h ⟨x, hx, rfl⟩, A.apply_symm_apply x⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h hx
    exact hyx ▸ (A.symm_apply_apply y).symm ▸ hy

private lemma subset_image_symm_iff_image_subset {A : E ≃ₗ[ℝ] E} {S₁ S₂ : Set E} :
    S₁ ⊆ (A.symm : E → E) '' S₂ ↔ (A : E → E) '' S₁ ⊆ S₂ := by
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h hx
    exact hyx ▸ (A.apply_symm_apply y).symm ▸ hy
  · intro h x hx; exact ⟨A x, h ⟨x, hx, rfl⟩, A.symm_apply_apply x⟩

/-- **Containment-chain optimality equivalence** (L1146–1177): for any `c` attaining
`c +ᵥ (inradiusWrt K L • L) ⊆ K`, the chain `(diameterWrt K L)⁻¹ • (K - K) ⊆ L ⊆
(inradiusWrt K L)⁻¹ • ((-c) +ᵥ K)` is affinely-optimal if and only if `K` minimizes
`D(A '' K, L) / r(A '' K, L)` over all invertible linear maps `A : E ≃ₗ[ℝ] E`. -/
theorem isAffinelyOptimal_diameterInradius_chain_iff [FiniteDimensional ℝ E] [Nontrivial E]
    {K L : Set E} (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    (hL_sym : hL.toConvexBody.IsOriginSymmetric) {c : E}
    (hc : c +ᵥ (inradiusWrt K L • L) ⊆ K) :
    IsAffinelyOptimal L (K - K) ((-c) +ᵥ K) 0 0 (diameterWrt K L)⁻¹ (inradiusWrt K L)⁻¹ ↔
      ∀ A : E ≃ₗ[ℝ] E,
        diameterWrt K L / inradiusWrt K L ≤
          diameterWrt ((A : E → E) '' K) L / inradiusWrt ((A : E → E) '' K) L := by
  let D : ℝ := diameterWrt K L
  let r₀ : ℝ := inradiusWrt K L
  have hD : 0 < D := diameterWrt_pos hK hL hL_sym
  have hr₀ : 0 < r₀ := inradiusWrt_pos hK hL
  have hchain_in : (0 : E) +ᵥ (D⁻¹ • (K - K)) ⊆ L := by
    rw [zero_vadd]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hzw⟩ := differenceBody_subset_diameterWrt hK hL hL_sym hz
    dsimp only at hzw ⊢
    rwa [← hzw, inv_smul_smul₀ hD.ne']
  have hchain_out : L ⊆ (0 : E) +ᵥ (r₀⁻¹ • ((-c) +ᵥ K)) := by
    rw [zero_vadd]
    intro u hu
    refine ⟨-c + (c + r₀ • u), ⟨c + r₀ • u, hc ⟨r₀ • u, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    change r₀⁻¹ • (-c + (c + r₀ • u)) = u
    rw [neg_add_cancel_left, inv_smul_smul₀ hr₀.ne']
  rw [isAffinelyOptimal_iff_linearEquiv hK.differenceBody.nonempty_interior]
  constructor
  · rintro ⟨_, _, _, _, hopt⟩ A
    have hKA : Convex.IsConvexBody ((A : E → E) '' K) := hK.image_affineEquiv A.toAffineEquiv
    let DA : ℝ := diameterWrt ((A : E → E) '' K) L
    let rA : ℝ := inradiusWrt ((A : E → E) '' K) L
    have hDA : 0 < DA := diameterWrt_pos hKA hL hL_sym
    have hrA : 0 < rA := inradiusWrt_pos hKA hL
    obtain ⟨cA, hcA⟩ := exists_vadd_smul_subset_inradiusWrt hKA hL
    have hs₁ : (0 : E) +ᵥ (DA⁻¹ • (K - K)) ⊆ (A.symm : E → E) '' L := by
      rw [zero_vadd, subset_image_symm_iff_image_subset, linearEquiv_image_smul',
        linearEquiv_image_sub]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hzw⟩ := differenceBody_subset_diameterWrt hKA hL hL_sym hz
      dsimp only at hzw ⊢
      rwa [← hzw, inv_smul_smul₀ hDA.ne']
    let d' : E := A.symm (rA⁻¹ • (A c - cA))
    have hs₂ : (A.symm : E → E) '' L ⊆ d' +ᵥ (rA⁻¹ • ((-c) +ᵥ K)) := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨k, hk, hk_eq⟩ := hcA ⟨rA • u, ⟨u, hu, rfl⟩, rfl⟩
      have hk_eq' : A k = cA + rA • u := by simpa [vadd_eq_add] using hk_eq
      refine ⟨rA⁻¹ • (-c + k), ⟨-c + k, ⟨k, hk, rfl⟩, rfl⟩, ?_⟩
      dsimp only [d']
      rw [vadd_eq_add]
      apply A.injective
      rw [map_add, A.apply_symm_apply, map_smul, map_add, map_neg, ← smul_add]
      have hsum : (A c - cA) + (-A c + A k) = rA • u := by rw [hk_eq']; abel
      rw [hsum, inv_smul_smul₀ hrA.ne', A.apply_symm_apply]
    have hratio := hopt A.symm 0 d' DA⁻¹ rA⁻¹ (inv_pos.mpr hDA) (inv_pos.mpr hrA) hs₁ hs₂
    simpa [div_eq_mul_inv, mul_comm] using hratio
  · intro hmin
    refine ⟨inv_pos.mpr hD, inv_pos.mpr hr₀, hchain_in, hchain_out,
      fun T c' d' r' R' hr' hR' hs₁ hs₂ ↦ ?_⟩
    let A : E ≃ₗ[ℝ] E := T.symm
    have hKA : Convex.IsConvexBody ((A : E → E) '' K) := hK.image_affineEquiv A.toAffineEquiv
    let DA : ℝ := diameterWrt ((A : E → E) '' K) L
    let rA : ℝ := inradiusWrt ((A : E → E) '' K) L
    have hDA : 0 < DA := diameterWrt_pos hKA hL hL_sym
    have hrA : 0 < rA := inradiusWrt_pos hKA hL
    have hs₁_nosym : r' • (K - K) ⊆ (T : E → E) '' L := by
      have hsym_T : -((T : E → E) '' L) = (T : E → E) '' L := by
        ext z
        simp only [Set.mem_neg, Set.mem_image]
        constructor
        · rintro ⟨x, hx, h⟩; exact ⟨-x, hL_sym.neg_mem hx, by rw [map_neg, h, neg_neg]⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨-x, hL_sym.neg_mem hx, map_neg T x⟩
      exact subset_of_vadd_subset_of_symmetric (neg_smul_sub_self_eq K r') hsym_T
        (hL.convex.linear_image (T : E →ₗ[ℝ] E)) hs₁
    have hDA_le : DA ≤ r'⁻¹ := by
      rw [diameterWrt_le_iff_differenceBody_subset hKA hL hL_sym (inv_pos.mpr hr').le]
      rw [← image_symm_subset_iff_subset_image] at hs₁_nosym
      change (A : E → E) '' (r' • (K - K)) ⊆ L at hs₁_nosym
      rw [linearEquiv_image_smul', linearEquiv_image_sub] at hs₁_nosym
      rintro z hz
      exact ⟨r' • z, hs₁_nosym (Set.smul_mem_smul_set hz), inv_smul_smul₀ hr'.ne' z⟩
    have hrA_ge : R'⁻¹ ≤ rA := by
      let c_in : E := -(R'⁻¹ • (A d' - R' • A c))
      refine le_inradiusWrt_of_vadd_smul_subset hKA hL (inv_pos.mpr hR').le (c := c_in) ?_
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hTu : T u ∈ d' +ᵥ (R' • ((-c) +ᵥ K)) := hs₂ ⟨u, hu, rfl⟩
      obtain ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, hEq⟩ := hTu
      have hEq' : d' + R' • (-c + k) = T u := by simpa [vadd_eq_add] using hEq
      have hAu : A d' + R' • (-A c + A k) = u := by
        have h1 := congrArg A hEq'
        simpa [A, map_add, map_smul, map_neg] using h1
      have hAk : c_in + R'⁻¹ • u = A k := by
        dsimp [c_in]
        rw [← hAu, smul_sub, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hR'.ne', one_smul,
          one_smul]
        abel
      change c_in + R'⁻¹ • u ∈ (A : E → E) '' K
      rw [hAk]
      exact ⟨k, hk, rfl⟩
    have hbound : DA / rA ≤ R' / r' := by
      calc DA / rA = rA⁻¹ * DA := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ R' * r'⁻¹ := by
            refine mul_le_mul ?_ hDA_le hDA.le hR'.le
            exact (inv_le_iff_one_le_mul₀ hrA).mpr
              ((inv_le_iff_one_le_mul₀ hR').mp hrA_ge |>.trans_eq (mul_comm _ _))
        _ = R' / r' := (div_eq_mul_inv R' r').symm
    have hopt_base : D / r₀ ≤ R' / r' := (hmin A).trans hbound
    simpa [div_eq_mul_inv, mul_comm] using hopt_base

/-- Forward correspondence (L1181): every contact pair `(w, β)` of `L` and
`(diameterWrt K L)⁻¹ • (K - K)` arises from a diameter triple `(y, z, s • β)` with `s > 0`
and `w = (diameterWrt K L)⁻¹ • (y - z)`. -/
theorem exists_isDiameterTriple_of_isContactPair [Nontrivial E] {K L : Set E}
    (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    (hL_sym : hL.toConvexBody.IsOriginSymmetric) {w β : E}
    (hcp : IsContactPair L ((diameterWrt K L)⁻¹ • (K - K)) w β) :
    ∃ y z : E, ∃ s : ℝ, 0 < s ∧
      IsDiameterTriple K L y z (s • β) ∧ w = (diameterWrt K L)⁻¹ • (y - z) := by
  let D : ℝ := diameterWrt K L
  have hD : 0 < D := diameterWrt_pos hK hL hL_sym
  have h0L := zero_mem_interior_of_isOriginSymmetric hL hL_sym
  obtain ⟨⟨hwL, hwK⟩, hβ_ne, hle⟩ := isContactPair_iff.mp hcp
  have hsub : D⁻¹ • (K - K) ⊆ L := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, hzu⟩ := differenceBody_subset_diameterWrt hK hL hL_sym hz
    dsimp only at hzu ⊢
    rwa [← hzu, inv_smul_smul₀ hD.ne']
  have hleL : ∀ x ∈ L, ⟪β, x⟫_ℝ ≤ ⟪β, w⟫_ℝ := fun x hx ↦ hle x (Or.inl hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0L)
  have hβ_norm : 0 < ‖β‖ := norm_pos_iff.mpr hβ_ne
  have hball_pt : ((δ / 2) / ‖β‖) • β ∈ L := hball <| by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hcalc : (δ / 2) / ‖β‖ * ‖β‖ = δ / 2 := by field_simp [hβ_norm.ne']
    rw [hcalc]
    exact half_lt_self hδ
  have hbw_pos : 0 < ⟪β, w⟫_ℝ := by
    have hpt := hleL _ hball_pt
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq] at hpt
    have hpos : 0 < (δ / 2) / ‖β‖ * (‖β‖ * ‖β‖) := by positivity
    exact hpos.trans_le hpt
  let s : ℝ := (⟪β, w⟫_ℝ)⁻¹
  have hs : 0 < s := inv_pos.mpr hbw_pos
  have hw_mem : w ∈ D⁻¹ • (K - K) :=
    ((hK.differenceBody.isCompact.smul D⁻¹).isClosed.closure_eq ▸ frontier_subset_closure hwK)
  obtain ⟨_, ⟨y, hy, z, hz, rfl⟩, hwyz⟩ := hw_mem
  have hw_eq : w = D⁻¹ • (y - z) := hwyz.symm
  have hgw : gauge L w = 1 :=
    (gauge_eq_one_iff_mem_frontier hL.convex (mem_interior_iff_mem_nhds.mp h0L)).mpr hwL
  have hgyz : gauge L (y - z) = D := by
    rw [show y - z = D • w by rw [hw_eq, smul_inv_smul₀ hD.ne'],
      gauge_smul_of_nonneg hD.le, smul_eq_mul, hgw, mul_one]
  refine ⟨y, z, s, hs, isDiameterTriple_iff.mpr ⟨hy, hz, ?_, ?_, hgyz⟩, hw_eq⟩
  · rw [InnerProductSpace.mem_oneSidedPolar]
    intro x hx
    rw [real_inner_smul_right, real_inner_comm]
    exact (mul_le_mul_of_nonneg_left (hleL x hx) hs.le).trans_eq (inv_mul_cancel₀ hbw_pos.ne')
  · rw [show y - z = D • w by rw [hw_eq, smul_inv_smul₀ hD.ne'],
      real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    rw [show D * (s * ⟪β, w⟫_ℝ) = D * ((⟪β, w⟫_ℝ)⁻¹ * ⟪β, w⟫_ℝ) from rfl,
      inv_mul_cancel₀ hbw_pos.ne', mul_one, hw_eq, smul_inv_smul₀ hD.ne', hgyz]

/-- Backward correspondence (L1181): every diameter triple `(y, z, b)` of `K` with respect to `L`
yields a contact pair `((diameterWrt K L)⁻¹ • (y - z), b)` of `L` and
`(diameterWrt K L)⁻¹ • (K - K)`. -/
theorem isContactPair_of_isDiameterTriple [Nontrivial E] {K L : Set E}
    (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    (hL_sym : hL.toConvexBody.IsOriginSymmetric) {y z b : E}
    (htr : IsDiameterTriple K L y z b) :
    IsContactPair L ((diameterWrt K L)⁻¹ • (K - K)) ((diameterWrt K L)⁻¹ • (y - z)) b := by
  let D : ℝ := diameterWrt K L
  have hD : 0 < D := diameterWrt_pos hK hL hL_sym
  have h0L := zero_mem_interior_of_isOriginSymmetric hL hL_sym
  obtain ⟨hy, hz, hb_pol, hinner, hgauge⟩ := isDiameterTriple_iff.mp htr
  let w : E := D⁻¹ • (y - z)
  have hsub : D⁻¹ • (K - K) ⊆ L := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨q, hq, huq⟩ := differenceBody_subset_diameterWrt hK hL hL_sym hu
    dsimp only at huq ⊢
    rwa [← huq, inv_smul_smul₀ hD.ne']
  have hwL : w ∈ frontier L := by
    rw [← gauge_eq_one_iff_mem_frontier hL.convex (mem_interior_iff_mem_nhds.mp h0L),
      gauge_smul_of_nonneg (inv_nonneg.mpr hD.le), smul_eq_mul, hgauge, inv_mul_cancel₀ hD.ne']
  have hwK : w ∈ frontier (D⁻¹ • (K - K)) :=
    ⟨subset_closure ⟨y - z, Set.sub_mem_sub hy hz, rfl⟩,
      fun hw_int ↦ hwL.2 (interior_mono hsub hw_int)⟩
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    rw [hb0, inner_zero_right] at hinner
    linarith [hD, hgauge]
  have hbw : ⟪b, w⟫_ℝ = 1 := by
    dsimp [w]
    rw [real_inner_smul_right, real_inner_comm, hinner, hgauge, inv_mul_cancel₀ hD.ne']
  refine isContactPair_iff.mpr ⟨⟨hwL, hwK⟩, hb_ne, fun x hx ↦ ?_⟩
  have hxL : x ∈ L := hx.elim id (fun h ↦ hsub h)
  rw [hbw, real_inner_comm]
  exact InnerProductSpace.mem_oneSidedPolar.mp hb_pol x hxL

end Bridges

/-! ### 3. Section 3 Corollary 3 and Ellipsoid Converse -/

section Corollary3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma isContactPair_inner_rescaled {K L : Set E} {c x a : E} {r : ℝ} (hr : 0 < r) :
    IsContactPair L (r⁻¹ • ((-c) +ᵥ K)) (r⁻¹ • (x - c)) a ↔
      IsContactPair K (c +ᵥ (r • L)) x a := by
  have hK_eq : c +ᵥ (r • (r⁻¹ • ((-c) +ᵥ K))) = K := by
    ext z
    simp only [mem_vadd_set, mem_smul_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      rwa [smul_inv_smul₀ hr.ne', add_neg_cancel_left]
    · intro hz
      refine ⟨r • (r⁻¹ • (-c + z)), ⟨r⁻¹ • (-c + z), ⟨-c + z, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [smul_inv_smul₀ hr.ne', add_neg_cancel_left]
  have hL_eq : c +ᵥ (r • L) = c +ᵥ (r • L) := rfl
  have hx_eq : c +ᵥ (r • (r⁻¹ • (x - c))) = x := by
    rw [smul_inv_smul₀ hr.ne', vadd_eq_add, add_sub_cancel]
  rw [isContactPair_comm K (c +ᵥ (r • L)) x a]
  conv_rhs => rw [← hK_eq, ← hx_eq]
  rw [isContactPair_vadd_iff c (r • L) (r • (r⁻¹ • ((-c) +ᵥ K))) (r • (r⁻¹ • (x - c))) a,
    isContactPair_smul_pos_iff hr L (r⁻¹ • ((-c) +ᵥ K)) (r⁻¹ • (x - c)) a]

/-- **Section 3 Corollary 3 (necessity)**: if `K` minimizes `D(A '' K, L) / r(A '' K, L)` among all
invertible linear images of `K` (for an origin-symmetric convex body `L`), then for every `c` with
`c +ᵥ (inradiusWrt K L • L) ⊆ K`, there exist contact pairs `(x i, a i)` of `K` and
`c +ᵥ (inradiusWrt K L • L)`, diameter triples `(y j, z j, b j)` of `K` with respect to `L`, and
positive weights `lam i, mu j > 0` forming a balanced rank-one decomposition. -/
theorem cor_diameter_inradius_ratio {K L : Set E}
    (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    (hL_sym : hL.toConvexBody.IsOriginSymmetric)
    (hmin : ∀ A : E ≃ₗ[ℝ] E,
      diameterWrt K L / inradiusWrt K L ≤
        diameterWrt ((A : E → E) '' K) L / inradiusWrt ((A : E → E) '' K) L)
    {c : E} (hc : c +ᵥ (inradiusWrt K L • L) ⊆ K) :
    ∃ (N M : ℕ) (x a : Fin N → E) (y z b : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
      0 < N ∧ 0 < M ∧
      (∀ i, IsContactPair K (c +ᵥ (inradiusWrt K L • L)) (x i) (a i)) ∧
      (∀ j, IsDiameterTriple K L (y j) (z j) (b j)) ∧
      (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
      (∀ v : E, ∑ i, (lam i * ⟪v, a i⟫_ℝ) • x i =
        ∑ j, (mu j * ⟪v, b j⟫_ℝ) • (y j - z j)) ∧
      ∑ i, lam i • a i = 0 ∧ ∑ j, mu j • b j = 0 := by
  let D : ℝ := diameterWrt K L
  let r : ℝ := inradiusWrt K L
  have hD : 0 < D := diameterWrt_pos hK hL hL_sym
  have hr : 0 < r := inradiusWrt_pos hK hL
  have h0L := zero_mem_interior_of_isOriginSymmetric hL hL_sym
  have h0KK : (0 : E) ∈ interior (K - K) := by
    have hsym_KK : (hK.differenceBody.toConvexBody).IsOriginSymmetric := by
      rw [ConvexBody.isOriginSymmetric_iff]
      rintro z ⟨a, ha, b, hb, rfl⟩
      exact ⟨b, hb, a, ha, (neg_sub a b).symm⟩
    exact zero_mem_interior_of_isOriginSymmetric hK.differenceBody hsym_KK
  have h0Kc : (0 : E) ∈ interior ((-c) +ᵥ K) := by
    rw [interior_vadd]
    refine ⟨c, interior_mono hc ?_, by simp⟩
    rw [interior_vadd, interior_smul₀ hr.ne']
    exact ⟨0, by simpa using Set.smul_mem_smul_set (a := r) h0L, by simp⟩
  have hopt := (isAffinelyOptimal_diameterInradius_chain_iff hK hL hL_sym hc).mpr hmin
  obtain ⟨M, N, w, β, u, a, mu', lam', hM, hN, -, hcp_w, hcp_u, hmu', hlam', hEq', hsb', hsa', -⟩ :=
    thm_generaldecomp_ader hL hK.differenceBody (hK.vadd (-c)) h0KK h0Kc hopt
  have htr : ∀ j : Fin M, ∃ y z : E, ∃ s : ℝ, 0 < s ∧
      IsDiameterTriple K L y z (s • β j) ∧ w j = D⁻¹ • (y - z) := fun j ↦
    exists_isDiameterTriple_of_isContactPair hK hL hL_sym (by simpa using hcp_w j)
  choose y z s hs htriple hw_eq using htr
  let x : Fin N → E := fun i ↦ c + r • u i
  let b : Fin M → E := fun j ↦ s j • β j
  let lam : Fin N → ℝ := fun i ↦ lam' i / r
  let mu : Fin M → ℝ := fun j ↦ mu' j / (D * s j)
  refine ⟨N, M, x, a, y, z, b, lam, mu, hN, hM, ?_, htriple,
    fun i ↦ div_pos (hlam' i) hr, fun j ↦ div_pos (hmu' j) (mul_pos hD (hs j)),
    fun v ↦ ?_, ?_, ?_⟩
  · intro i
    have hcp_i : IsContactPair L (r⁻¹ • ((-c) +ᵥ K)) (u i) (a i) := by simpa using hcp_u i
    have hx_eq : r⁻¹ • (x i - c) = u i := by
      dsimp [x]; rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
    exact (isContactPair_inner_rescaled hr).mp (hx_eq ▸ hcp_i)
  · have hsum_a0 : ∑ i, lam' i * ⟪v, a i⟫_ℝ = 0 := by
      have h1 : ∑ i, lam' i * ⟪v, a i⟫_ℝ = ⟪v, ∑ i, lam' i • a i⟫_ℝ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
      rw [h1, hsa', inner_zero_right]
    have hLHS : ∑ i, (lam i * ⟪v, a i⟫_ℝ) • x i = ∑ i, (lam' i * ⟪v, a i⟫_ℝ) • u i := by
      have hx_exp : ∀ i, (lam i * ⟪v, a i⟫_ℝ) • x i =
          (r⁻¹ * (lam' i * ⟪v, a i⟫_ℝ)) • c + (lam' i * ⟪v, a i⟫_ℝ) • u i := fun i ↦ by
        dsimp [lam, x]
        rw [smul_add, smul_smul]
        congr 1
        · congr 1; ring
        · congr 1; field_simp [hr.ne']
      simp_rw [hx_exp]
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, hsum_a0, mul_zero,
        zero_smul, zero_add]
    have hRHS : ∑ j, (mu j * ⟪v, b j⟫_ℝ) • (y j - z j) = ∑ j, (mu' j * ⟪v, β j⟫_ℝ) • w j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hyz : y j - z j = D • w j := by rw [hw_eq j, smul_inv_smul₀ hD.ne']
      dsimp [mu, b]
      rw [hyz, real_inner_smul_right, smul_smul]
      congr 1
      field_simp [hD.ne', (hs j).ne']
    rw [hLHS, hRHS, (hEq' v).symm]
  · have h1 : ∑ i, lam i • a i = r⁻¹ • ∑ i, lam' i • a i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [lam]; rw [smul_smul, div_eq_inv_mul]
    rw [h1, hsa', smul_zero]
  · have h1 : ∑ j, mu j • b j = D⁻¹ • ∑ j, mu' j • β j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [mu, b]; rw [smul_smul, smul_smul]
      congr 1; field_simp [hD.ne', (hs j).ne']
    rw [h1, hsb', smul_zero]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma hasEllipsoidCenter_zero_of_isEllipsoid_isOriginSymmetric {L : Set E}
    (hL : Convex.IsConvexBody L) (hL_sym : hL.toConvexBody.IsOriginSymmetric)
    (hL_ell : Convex.IsEllipsoid L) :
    HasEllipsoidCenter L 0 := by
  obtain ⟨c, hc⟩ := exists_hasEllipsoidCenter hL_ell
  obtain ⟨T, hT⟩ := hasEllipsoidCenter_iff.mp hc
  have hnegL : -L = L := hL_sym.neg_coe
  have hT_neg : L = (-c) +ᵥ ((T : E → E) '' closedBall (0 : E) 1) := by
    conv_lhs => rw [← hnegL, hT]
    ext z
    constructor
    · intro hz
      rw [Set.mem_neg, mem_vadd_set] at hz
      obtain ⟨q, ⟨u, hu, rfl⟩, hqz⟩ := hz
      refine ⟨T (-u), ⟨-u, ?_, rfl⟩, ?_⟩
      · simpa [mem_closedBall_zero_iff] using hu
      · have hqz' : c + T u = -z := by simpa [vadd_eq_add] using hqz
        change (-c) +ᵥ T (-u) = z
        rw [vadd_eq_add, map_neg]
        calc -c + -(T u) = -(c + T u) := by abel
          _ = z := by rw [hqz', neg_neg]
    · intro hz
      rw [mem_vadd_set] at hz
      obtain ⟨q, ⟨u, hu, rfl⟩, hqz⟩ := hz
      rw [Set.mem_neg, mem_vadd_set]
      refine ⟨T (-u), ⟨-u, ?_, rfl⟩, ?_⟩
      · simpa [mem_closedBall_zero_iff] using hu
      · have hqz' : z = -c + T u := by simpa [vadd_eq_add] using hqz.symm
        change c +ᵥ T (-u) = -z
        rw [vadd_eq_add, map_neg, hqz']
        abel
  have hc_eq : c = -c :=
    hasEllipsoidCenter_unique (hasEllipsoidCenter_iff.mpr ⟨T, hT⟩)
      (hasEllipsoidCenter_iff.mpr ⟨T, hT_neg⟩)
  have hc0 : c = 0 := by
    have h2 : c + c = 0 := by nth_rw 2 [hc_eq]; exact add_neg_cancel c
    have hsm : (2 : ℝ) • c = 0 := by simpa [two_smul] using h2
    exact (smul_eq_zero.mp hsm).resolve_left two_ne_zero
  exact hc0 ▸ hasEllipsoidCenter_iff.mpr ⟨T, hT⟩

/-- **Section 3 Corollary 3 (ellipsoid converse)**: when `L` is additionally an ellipsoid, the
contact-pair / diameter-triple decomposition condition is both necessary and sufficient for `K` to
minimize `D(A '' K, L) / r(A '' K, L)` among all invertible linear images of `K`. -/
theorem cor_diameter_inradius_ratio_ellipsoid_iff {K L : Set E}
    (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    (hL_sym : hL.toConvexBody.IsOriginSymmetric) (hL_ell : Convex.IsEllipsoid L) :
    (∀ A : E ≃ₗ[ℝ] E,
      diameterWrt K L / inradiusWrt K L ≤
        diameterWrt ((A : E → E) '' K) L / inradiusWrt ((A : E → E) '' K) L) ↔
      ∀ c : E, c +ᵥ (inradiusWrt K L • L) ⊆ K →
        ∃ (N M : ℕ) (x a : Fin N → E) (y z b : Fin M → E)
          (lam : Fin N → ℝ) (mu : Fin M → ℝ),
          0 < N ∧ 0 < M ∧
          (∀ i, IsContactPair K (c +ᵥ (inradiusWrt K L • L)) (x i) (a i)) ∧
          (∀ j, IsDiameterTriple K L (y j) (z j) (b j)) ∧
          (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
          (∀ v : E, ∑ i, (lam i * ⟪v, a i⟫_ℝ) • x i =
            ∑ j, (mu j * ⟪v, b j⟫_ℝ) • (y j - z j)) ∧
          ∑ i, lam i • a i = 0 ∧ ∑ j, mu j • b j = 0 := by
  refine ⟨fun hmin _ hc ↦ cor_diameter_inradius_ratio hK hL hL_sym hmin hc, fun hcond ↦ ?_⟩
  let D : ℝ := diameterWrt K L
  let r : ℝ := inradiusWrt K L
  have hD : 0 < D := diameterWrt_pos hK hL hL_sym
  have hr : 0 < r := inradiusWrt_pos hK hL
  obtain ⟨c, hc⟩ := exists_vadd_smul_subset_inradiusWrt hK hL
  obtain ⟨N, M, x, a, y, z, b, lam, mu, hN, hM, hx, htr, hlam, hmu, hEq, hsa, hsb⟩ := hcond c hc
  let w : Fin M → E := fun j ↦ D⁻¹ • (y j - z j)
  let u : Fin N → E := fun i ↦ r⁻¹ • (x i - c)
  have hcp_w : ∀ j, IsContactPair L (D⁻¹ • (K - K)) (w j) (b j) := fun j ↦
    isContactPair_of_isDiameterTriple hK hL hL_sym (htr j)
  have hcp_u : ∀ i, IsContactPair L (r⁻¹ • ((-c) +ᵥ K)) (u i) (a i) := fun i ↦
    (isContactPair_inner_rescaled hr).mpr (by simpa [u, smul_inv_smul₀ hr.ne'] using hx i)
  have hsum_a0 (v : E) : ∑ i, lam i * ⟪v, a i⟫_ℝ = 0 := by
    have h1 : ∑ i, lam i * ⟪v, a i⟫_ℝ = ⟪v, ∑ i, lam i • a i⟫_ℝ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
    rw [h1, hsa, inner_zero_right]
  let M_op : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ ∑ j, (D * mu j * ⟪v, b j⟫_ℝ) • w j
      map_add' := fun v₁ v₂ ↦ by
        simp only [inner_add_left, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t v ↦ by
        simp only [real_inner_smul_left, RingHom.id_apply, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • w j) (by ring) }
  have hM_w (v : E) : ∑ j, (D * mu j * ⟪v, b j⟫_ℝ) • w j = M_op v := rfl
  have hM_u (v : E) : ∑ i, (r * lam i * ⟪v, a i⟫_ℝ) • u i = M_op v := by
    have hL_side : ∑ i, (r * lam i * ⟪v, a i⟫_ℝ) • u i = ∑ i, (lam i * ⟪v, a i⟫_ℝ) • x i := by
      have hterm (i : Fin N) : (r * lam i * ⟪v, a i⟫_ℝ) • u i =
          (lam i * ⟪v, a i⟫_ℝ) • x i - (lam i * ⟪v, a i⟫_ℝ) • c := by
        dsimp [u]
        rw [smul_smul,
          show r * lam i * ⟪v, a i⟫_ℝ * r⁻¹ = lam i * ⟪v, a i⟫_ℝ by field_simp [hr.ne'],
          smul_sub]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_a0 v, zero_smul, sub_zero]
    have hR_side : M_op v = ∑ j, (mu j * ⟪v, b j⟫_ℝ) • (y j - z j) := by
      change ∑ j, (D * mu j * ⟪v, b j⟫_ℝ) • (D⁻¹ • (y j - z j)) = _
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
      congr 1
      field_simp [hD.ne']
    rw [hL_side, hEq v, hR_side]
  have hader : IsAderDecompAt (D⁻¹ • (K - K)) L (r⁻¹ • ((-c) +ᵥ K)) M_op :=
    isAderDecompAt_iff.mpr ⟨M, N, w, b, u, a, fun j ↦ D * mu j, fun i ↦ r * lam i, hM, hN,
      hcp_w, hcp_u, fun j ↦ mul_pos hD (hmu j), fun i ↦ mul_pos hr (hlam i), hM_w, hM_u,
      by simp_rw [mul_smul, ← Finset.smul_sum, hsb, smul_zero],
      by simp_rw [mul_smul, ← Finset.smul_sum, hsa, smul_zero]⟩
  obtain ⟨T, hTL⟩ := hasEllipsoidCenter_iff.mp
    (hasEllipsoidCenter_zero_of_isEllipsoid_isOriginSymmetric hL hL_sym hL_ell)
  rw [zero_vadd] at hTL
  have hader_ball :=
    (isAderDecompAt_image_affineEquiv_iff T.symm.toAffineEquiv
      (D⁻¹ • (K - K)) L (r⁻¹ • ((-c) +ᵥ K)) M_op).mpr hader
  have hT_symm_L : (T.symm.toAffineEquiv : E → E) '' L = closedBall (0 : E) 1 := by
    rw [hTL]; ext q; simp
  rw [hT_symm_L] at hader_ball
  let S₁ : Set E := (T.symm.toAffineEquiv : E → E) '' (D⁻¹ • (K - K))
  let S₂ : Set E := (T.symm.toAffineEquiv : E → E) '' (r⁻¹ • ((-c) +ᵥ K))
  have hS₁_body : Convex.IsConvexBody S₁ :=
    (hK.differenceBody.smul (inv_pos.mpr hD).ne').image_affineEquiv T.symm.toAffineEquiv
  have hS₂_body : Convex.IsConvexBody S₂ :=
    ((hK.vadd (-c)).smul (inv_pos.mpr hr).ne').image_affineEquiv T.symm.toAffineEquiv
  have hS₁_in : S₁ ⊆ closedBall (0 : E) 1 := by
    rw [← hT_symm_L]
    refine Set.image_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, hzq⟩ := differenceBody_subset_diameterWrt hK hL hL_sym hz
    dsimp only at hzq ⊢
    rwa [← hzq, inv_smul_smul₀ hD.ne']
  have hS₂_out : closedBall (0 : E) 1 ⊆ S₂ := by
    rw [← hT_symm_L]
    refine Set.image_mono ?_
    intro q hq
    refine ⟨-c + (c + r • q), ⟨c + r • q, hc ⟨r • q, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    change r⁻¹ • (-c + (c + r • q)) = q
    rw [neg_add_cancel_left, inv_smul_smul₀ hr.ne']
  obtain ⟨N', M', y', a', z', b', lam', mu', hN', hM', hcp₁, hcp₂, hlam', hmu', hM₁, hM₂,
      hsa', hsb'⟩ := isAderDecompAt_iff.mp hader_ball
  have hy'_spec (i : Fin N') : y' i ∈ frontier (closedBall (0 : E) 1) ∩
      frontier ((0 : E) +ᵥ ((1 : ℝ) • S₁)) ∧ ∃ α : ℝ, 0 < α ∧ a' i = α • y' i := by
    obtain ⟨hy_fr, hy_norm, -, α, hα, ha_eq⟩ :=
      (isContactPair_closedBall_zero_iff one_pos (Or.inr hS₁_in)).mp (hcp₁ i).symm
    rw [← mem_sphere_zero_iff_norm, ← frontier_closedBall (0 : E) one_ne_zero] at hy_norm
    exact ⟨⟨hy_norm, by simpa using hy_fr⟩, α, hα, ha_eq⟩
  have hz'_spec (j : Fin M') : z' j ∈ frontier (closedBall (0 : E) 1) ∩
      frontier ((0 : E) +ᵥ ((1 : ℝ) • S₂)) ∧ ∃ β : ℝ, 0 < β ∧ b' j = β • z' j := by
    obtain ⟨hz_fr, hz_norm, -, β, hβ, hb_eq⟩ :=
      (isContactPair_closedBall_zero_iff one_pos (Or.inl hS₂_out)).mp (hcp₂ j).symm
    rw [← mem_sphere_zero_iff_norm, ← frontier_closedBall (0 : E) one_ne_zero] at hz_norm
    exact ⟨⟨hz_norm, by simpa using hz_fr⟩, β, hβ, hb_eq⟩
  choose α hα ha_eq using fun i ↦ (hy'_spec i).2
  choose β hβ hb_eq using fun j ↦ (hz'_spec j).2
  have hopt_ball : IsAffinelyOptimal (closedBall (0 : E) 1) S₁ S₂ 0 0 1 1 :=
    (thm_euclidean2_one_iff_three hS₁_body hS₂_body one_pos one_pos
      (by simpa using hS₁_in) (by simpa using hS₂_out)).mpr
      ⟨N', M', y', z', fun i ↦ lam' i * α i, fun j ↦ mu' j * β j, hN', hM',
        fun i ↦ (hy'_spec i).1, fun j ↦ (hz'_spec j).1,
        fun i ↦ mul_pos (hlam' i) (hα i), fun j ↦ mul_pos (hmu' j) (hβ j),
        fun v ↦ by
          have hv := (hM₁ v).trans (hM₂ v).symm
          simpa [ha_eq, hb_eq, real_inner_smul_right, mul_assoc] using hv,
        by simpa [ha_eq, smul_smul] using hsa',
        by simpa [hb_eq, smul_smul] using hsb'⟩
  have hopt_img := hopt_ball.image_affineEquiv T.toAffineEquiv
  have hT_S₁ : (T.toAffineEquiv.linear : E → E) '' S₁ = D⁻¹ • (K - K) := by
    change (T : E → E) '' ((T.symm : E → E) '' (D⁻¹ • (K - K))) = _
    ext q
    simp only [mem_image, exists_exists_and_eq_and, T.apply_symm_apply, exists_eq_right]
  have hT_S₂ : (T.toAffineEquiv.linear : E → E) '' S₂ = r⁻¹ • ((-c) +ᵥ K) := by
    change (T : E → E) '' ((T.symm : E → E) '' (r⁻¹ • ((-c) +ᵥ K))) = _
    ext q
    simp only [mem_image, exists_exists_and_eq_and, T.apply_symm_apply, exists_eq_right]
  have hT_ball : (T.toAffineEquiv : E → E) '' closedBall (0 : E) 1 = L := hTL.symm
  rw [hT_ball, hT_S₁, hT_S₂, show T.toAffineEquiv 0 = 0 by simp] at hopt_img
  have hopt_chain : IsAffinelyOptimal L (K - K) ((-c) +ᵥ K) 0 0 D⁻¹ r⁻¹ :=
    (isAffinelyOptimal_vadd_smul_iff L (K - K) ((-c) +ᵥ K) (inv_pos.mpr hD) (inv_pos.mpr hr)).mpr
      (by simpa [zero_vadd] using hopt_img)
  exact (isAffinelyOptimal_diameterInradius_chain_iff hK hL hL_sym hc).mp hopt_chain

end Corollary3

end Papers.arxiv_2602_14847
