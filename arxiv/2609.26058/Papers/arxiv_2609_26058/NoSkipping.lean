module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.ReturnArithmetic
public import Papers.arxiv_2609_26058.PolygonCriterion
public import Papers.arxiv_2609_26058.Saturation
public import PaperLib.Geometry.Polygon.Basic

import Papers.arxiv_2609_26058.SideAssignment
import Papers.arxiv_2609_26058.ProjectiveHolonomy
import Papers.arxiv_2609_26058.ChainGeometry
import Papers.arxiv_2609_26058.ChainHolonomy
import Papers.arxiv_2609_26058.PolygonTowers
import PaperLib.Geometry.Polygon.Convex.Basic
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# No-Skipping Theorem for Minimal Invariant Polygons (`thm:no-skipping`)

Formalization of Section 3.3 (`thm:no-skipping` and `eq:network-disjointness`) of *A proof of
the Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* `network_disjointness`: arithmetic disjointness between returning sides `σ(M)` of the moving
  bases and the internal chain sides `J`.
* `no_skipping`: under the saturation boundary-contact property and `gcd(N, κ) < φ`, any
  consecutive record yields step `Δ = φ - recordDeficit N κ h' = 1`.

All declarations live in `namespace Papers.arxiv_2609_26058` under standard Lean axioms.
-/

public section

open scoped ComplexConjugate Pointwise RealInnerProductSpace
open Matrix Set

namespace Papers.arxiv_2609_26058

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Auxiliary Arithmetic, Continuity, and Tower Lemmas -/

/-- **Network disjointness (`eq:network-disjointness`)**: for `2 ≤ ℓ`, `2 * ℓ ≤ φ + 1`, and
`ε ∈ {1, -1}`, the returning side indices `k_* + ε * t` (`0 ≤ t < ℓ`) and the internal chain
side indices `k_* - ε * r` (`1 ≤ r < ℓ`) are disjoint modulo `φ`. -/
theorem network_disjointness {φ ℓ : ℕ} (h2ℓ : 2 * ℓ ≤ φ + 1)
    {kStar : ℤ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {t r : ℕ} (ht : t < ℓ) (hr1 : 1 ≤ r) (hr : r < ℓ) :
    (kStar + ε * (t : ℤ)) % (φ : ℤ) ≠ (kStar - ε * (r : ℤ)) % (φ : ℤ) := by
  intro heq
  have hdvdZ : (φ : ℤ) ∣ ε * ((t : ℤ) + (r : ℤ)) := by
    simpa [show kStar + ε * (t : ℤ) - (kStar - ε * (r : ℤ)) =
      ε * ((t : ℤ) + (r : ℤ)) by ring] using Int.modEq_iff_dvd.mp heq.symm
  have hdvdN : φ ∣ t + r := by
    rcases hε with rfl | rfl
    · exact Int.ofNat_dvd.mp (by simpa using hdvdZ)
    · exact Int.ofNat_dvd.mp (by simpa using hdvdZ.neg_right)
  have hle : φ ≤ t + r := Nat.le_of_dvd (by omega) hdvdN
  omega

private lemma finOfNat_sub_one {N a : ℕ} [NeZero N] (ha : 1 ≤ a) :
    Fin.ofNat N a - 1 = Fin.ofNat N (a - 1) := by
  rw [← finOfInt_natCast, ← finOfInt_one, ← finOfInt_sub,
    show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega, finOfInt_natCast]

private lemma returnPerm_injOn {φ Δ : ℕ} (hΔ : Δ ≤ φ) {x y : ℕ}
    (hx1 : 1 ≤ x) (hxφ : x ≤ φ) (hy1 : 1 ≤ y) (hyφ : y ≤ φ)
    (heq : returnPerm φ Δ x = returnPerm φ Δ y) : x = y := by
  rw [returnPerm_def, returnPerm_def] at heq
  split_ifs at heq <;> omega

private lemma fin_add_finOfInt_eq {N : ℕ} [NeZero N] (k₀ : Fin N) (m : ℤ) :
    k₀ + finOfInt N m = finOfInt N ((k₀.1 : ℤ) + m) := by
  rw [finOfInt_add, finOfInt_fin_val]

private lemma mulLeft_affineEquiv_apply {ζ : ℂ} (hζ : ζ ≠ 0) :
    ∃ F : ℂ ≃ᵃ[ℝ] ℂ, (∀ z : ℂ, F z = ζ * z) ∧ (∀ r : ℕ, ∀ z : ℂ, F^[r] z = ζ ^ r * z) ∧
      (∀ r : ℕ, ∀ z : ℂ, (F ^ r) z = F^[r] z) ∧
      (∀ S : Set ℂ, F '' S = ζ • S) := by
  let Lζ : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := (ζ * ·)
      invFun := (ζ⁻¹ * ·)
      left_inv := fun z ↦ by simp [← mul_assoc, inv_mul_cancel₀ hζ]
      right_inv := fun z ↦ by simp [← mul_assoc, mul_inv_cancel₀ hζ]
      map_add' := fun x y ↦ mul_add ζ x y
      map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring }
  let F : ℂ ≃ᵃ[ℝ] ℂ := Lζ.toAffineEquiv
  have hF : ∀ z : ℂ, F z = ζ * z := fun _ ↦ rfl
  have hF_iter : ∀ r : ℕ, ∀ z : ℂ, F^[r] z = ζ ^ r * z := fun r z ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', hF, ih, pow_succ', mul_assoc]
  have hF_pow : ∀ r : ℕ, ∀ z : ℂ, (F ^ r) z = F^[r] z := fun r z ↦ by
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ', Function.iterate_succ_apply']; exact congrArg F ih
  have hF_img : ∀ S : Set ℂ, F '' S = ζ • S := fun S ↦ by
    ext y; simp [Set.mem_smul_set, hF]
  exact ⟨F, hF, hF_iter, hF_pow, hF_img⟩

private lemma zeta_ne_zero {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) {ζ : ℂ}
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    {κ : ℕ} {β : Fin N → ℝ} (hβ : ∀ i : Fin N, 0 ≤ β i ∧ β i < 1)
    (hcontacts : ∀ i : Fin N,
      ζ * poly (i - Fin.ofNat N κ) = β i • poly (i - 1) + (1 - β i) • poly i) :
    ζ ≠ 0 := by
  intro hζ0
  have hc1 := hcontacts 1
  have hc3 := hcontacts (3 : Fin N)
  rw [hζ0, zero_mul] at hc1 hc3
  have h01 : (1 : Fin N) - 1 = 0 := sub_self 1
  have h32 : (3 : Fin N) - 1 = (2 : Fin N) := by
    simpa using finOfNat_sub_one (N := N) (a := 3) (by omega)
  have hrot2 : finRotate N (2 : Fin N) = (3 : Fin N) := by
    rw [finRotate_apply]; ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < N),
      Nat.mod_eq_of_lt (by omega : 2 < N), Nat.mod_eq_of_lt (by omega : 3 < N)]
  have h0_ne2 : (0 : Fin N) ≠ 2 := by
    intro h; have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < N)] at this
  have h0_ne3 : (0 : Fin N) ≠ 3 := by
    intro h; have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 3 < N)] at this
  have h1_ne2 : (1 : Fin N) ≠ 2 := by
    intro h; have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega : 2 < N)] at this
  have h1_ne3 : (1 : Fin N) ≠ 3 := by
    intro h; have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega : 3 < N)] at this
  have hp0 := hpoly.vertex_mem_openEdgeHalfPlane 2 0 h0_ne2 (hrot2 ▸ h0_ne3)
  have hp1 := hpoly.vertex_mem_openEdgeHalfPlane 2 1 h1_ne2 (hrot2 ▸ h1_ne3)
  have h0_mem : (0 : ℂ) ∈ poly.openEdgeHalfPlane Complex.orientation 2 := by
    rw [hc1, h01]
    exact (poly.convex_openEdgeHalfPlane Complex.orientation 2) hp0 hp1
      (hβ 1).1 (sub_nonneg.mpr (hβ 1).2.le) (by ring)
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, hrot2, vsub_eq_sub, vsub_eq_sub]
    at h0_mem
  have harea0 : Complex.orientation.areaForm (poly 3 - poly 2) (0 - poly 2) = 0 := by
    rw [hc3, h32]
    have hsub : β 3 • poly 2 + (1 - β 3) • poly 3 - poly 2 = (1 - β 3) • (poly 3 - poly 2) := by
      calc β 3 • poly 2 + (1 - β 3) • poly 3 - poly 2
          = β 3 • poly 2 + (1 - β 3) • poly 3 - (β 3 + (1 - β 3)) • poly 2 := by norm_num
        _ = (1 - β 3) • (poly 3 - poly 2) := by module
    rw [hsub, map_smul, Complex.orientation.areaForm_apply_self, smul_zero]
  linarith

private lemma eventually_mem_openSegment_on_line {A B z : ℝ → ℂ}
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0) (hz : ContinuousAt z 0)
    (hAB0 : A 0 ≠ B 0) (hz0 : z 0 ∈ openSegment ℝ (A 0) (B 0))
    (hcol : ∀ᶠ τ in nhds (0 : ℝ), z τ ∈ affineSpan ℝ ({A τ, B τ} : Set ℂ)) :
    ∀ᶠ τ in nhds (0 : ℝ), z τ ∈ openSegment ℝ (A τ) (B τ) := by
  let s : ℝ → ℝ := fun τ ↦ ⟪z τ - A τ, B τ - A τ⟫ / ‖B τ - A τ‖ ^ 2
  have hBA_ne : B 0 - A 0 ≠ 0 := sub_ne_zero.mpr hAB0.symm
  have hnorm_pos : 0 < ‖B 0 - A 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hBA_ne)
  have hs_cont : ContinuousAt s 0 :=
    ((hz.sub hA).inner (hB.sub hA)).div (((hB.sub hA).norm).pow 2) hnorm_pos.ne'
  obtain ⟨u₀, v₀, _, hv₀, huv₀, hz_eq⟩ := hz0
  have hs0 : s 0 = v₀ := by
    change ⟪z 0 - A 0, B 0 - A 0⟫ / ‖B 0 - A 0‖ ^ 2 = v₀
    have hdiff : z 0 - A 0 = v₀ • (B 0 - A 0) := by
      rw [← hz_eq]
      calc u₀ • A 0 + v₀ • B 0 - A 0 = u₀ • A 0 + v₀ • B 0 - (u₀ + v₀) • A 0 := by
            rw [huv₀, one_smul]
        _ = v₀ • (B 0 - A 0) := by module
    rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ hnorm_pos.ne']
  have hs_Ioo : ∀ᶠ τ in nhds (0 : ℝ), s τ ∈ Set.Ioo (0 : ℝ) 1 :=
    hs_cont.eventually (isOpen_Ioo.mem_nhds ⟨by rw [hs0]; exact hv₀, by rw [hs0]; linarith⟩)
  have hne_ev : ∀ᶠ τ in nhds (0 : ℝ), B τ - A τ ≠ 0 :=
    (hB.sub hA).eventually_ne hBA_ne
  filter_upwards [hcol, hs_Ioo, hne_ev] with τ hτ_col hτ_Ioo hτ_ne
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hτ_col
  have hr_eq : r = s τ := by
    change r = ⟪z τ - A τ, B τ - A τ⟫ / ‖B τ - A τ‖ ^ 2
    have hdiff : z τ - A τ = r • (B τ - A τ) := by
      rw [← hr, AffineMap.lineMap_apply_module]; module
    rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hτ_ne)).ne']
  rw [← hr, hr_eq, AffineMap.lineMap_apply_module]
  exact ⟨1 - s τ, s τ, sub_pos.mpr hτ_Ioo.2, hτ_Ioo.1, by ring, rfl⟩

private lemma affineSpan_pair_eq_of_mem_finrank_one {L : AffineSubspace ℝ ℂ}
    (hL : Module.finrank ℝ L.direction = 1) {a b : ℂ} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) : affineSpan ℝ ({a, b} : Set ℂ) = L := by
  have hle : affineSpan ℝ ({a, b} : Set ℂ) ≤ L :=
    affineSpan_le.mpr (by rintro x (rfl | rfl) <;> assumption)
  have hdim : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℂ)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  exact AffineSubspace.ext_of_direction_eq
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by rw [hdim, hL]))
    ⟨a, left_mem_affineSpan_pair ℝ a b, ha⟩

private lemma not_mem_vertexSet_of_mem_openSegment {N : ℕ} [NeZero N] {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) {i : Fin N} {z : ℂ}
    (hz : z ∈ openSegment ℝ (poly (i - 1)) (poly i)) : z ∉ poly.vertexSet := by
  intro hv
  rw [← hpoly.extremePoints_hull] at hv
  have h1 := (mem_extremePoints_iff_left.mp hv).2 _ (poly.apply_mem_hull ℝ (i - 1)) _
    (poly.apply_mem_hull ℝ i) hz
  rw [openSegment_symm] at hz
  have h2 := (mem_extremePoints_iff_left.mp hv).2 _ (poly.apply_mem_hull ℝ i) _
    (poly.apply_mem_hull ℝ (i - 1)) hz
  have hne : poly (i - 1) ≠ poly i := by
    have h := hpoly.isWeaklyPosConvex.hasNondegenerateEdges (i - 1)
    simpa [finRotate_apply] using h
  exact hne (h1.trans h2.symm)

private lemma complex_tower_data {N : ℕ} [NeZero N] {ζ : ℂ}
    {poly : Polygon ℂ N} {κ φ h h' : ℕ} {β : Fin N → ℝ}
    (hκ1 : 1 ≤ κ) (hκN : κ < N) (hφ1 : 1 ≤ φ) (hφN : φ ≤ N)
    (hcons : ConsecutiveRecord N κ h h') (hdef : recordDeficit N κ h = φ)
    (hβ : ∀ i : Fin N, 0 ≤ β i ∧ β i < 1)
    (hcontacts : ∀ i : Fin N,
      ζ * poly (i - Fin.ofNat N κ) = β i • poly (i - 1) + (1 - β i) • poly i)
    (hβ_lt : φ < N → ∀ i : Fin N, 0 < β i ↔ 1 ≤ i.val ∧ i.val ≤ φ)
    (hβ_eq : φ = N → ∀ i : Fin N, 0 < β i) :
    let ν' := recordDeficit N κ h'; let q := h' - h; let Δ := φ - ν'
    0 < Δ ∧ Δ < φ ∧ 0 < q ∧
    q * φ + h * Δ = N ∧ Nat.gcd Δ φ = Nat.gcd N κ ∧
    Function.Bijective (suspensionMap N κ φ Δ q h (by omega)) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ φ → 0 < β (Fin.ofNat N m)) ∧
    (∀ j : Fin φ,
      let H := towerHeight φ Δ q h (j.1 + 1); let σ := returnPerm φ Δ (j.1 + 1)
      (∀ t : Fin H,
        ζ ^ t.1 * poly (Fin.ofNat N (j.1 + 1)) =
          poly (suspensionMap N κ φ Δ q h (by omega) ⟨j, t⟩)) ∧
      1 ≤ σ ∧ σ ≤ φ ∧
      ζ ^ H * poly (Fin.ofNat N (j.1 + 1)) =
        β (Fin.ofNat N σ) • poly (Fin.ofNat N σ - 1) +
          (1 - β (Fin.ofNat N σ)) • poly (Fin.ofNat N σ)) ∧
    ζ ^ h * poly (Fin.ofNat N φ) = poly 0 ∧
    (φ + h * κ) % N = 0 ∧
    ζ ^ q * poly 0 =
      β (Fin.ofNat N Δ) • poly (Fin.ofNat N Δ - 1) +
        (1 - β (Fin.ofNat N Δ)) • poly (Fin.ofNat N Δ) := by
  have hN : 0 < N := by omega
  have hrb := record_basis hκ1 hκN hcons
  have htd := tower_data_of_consecutive_record hκ1 hκN hcons
  dsimp only at hrb htd
  rw [hdef] at hrb htd
  rcases hrb with ⟨_, hq_pos, hΔ_pos, hΔ_lt, _, _, _, _, hqφ, hgcd_rb, _⟩
  rcases htd with ⟨_, _, _, hΔφ, _, hq_lin, hh_lin, hqκ, hhκ, _, hgcd_td⟩
  set ν' := recordDeficit N κ h'; set q := h' - h; set Δ := φ - ν'
  have hbij := suspensionMap_bijective_of_consecutiveRecord hκ1 hκN hcons
  dsimp only at hbij; rw [hdef] at hbij
  have hφ_lt_of_tower : 1 < q ∨ 0 < h → φ < N := fun hcase ↦ by
    rcases hcase with hq2 | hh1
    · have h2φ : 2 * φ ≤ q * φ := Nat.mul_le_mul_right φ hq2; omega
    · have hhΔ : 1 ≤ h * Δ := Nat.mul_pos hh1 hΔ_pos
      have h1φ : φ ≤ q * φ := Nat.le_mul_of_pos_left φ hq_pos; omega
  have hpos_Icc : ∀ m : ℕ, 1 ≤ m → m ≤ φ → 0 < β (Fin.ofNat N m) := fun m hm1 hmφ ↦ by
    by_cases hφ_lt : φ < N
    · rw [hβ_lt hφ_lt, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨hm1, hmφ⟩
    · exact hβ_eq (by omega) _
  have hzero_tower : ∀ (j : Fin φ) (s : ℕ), 1 ≤ s → s < towerHeight φ Δ q h (j.1 + 1) →
      β (Fin.ofNat N (j.1 + 1) + Fin.ofNat N (s * κ)) = 0 := by
    intro j s hs1 hsH
    have hφ_lt : φ < N := by
      by_contra hge
      have hq1 : q = 1 := by
        by_contra hne; exact hge (hφ_lt_of_tower (Or.inl (by omega)))
      have hh0 : h = 0 := by
        by_contra hne; exact hge (hφ_lt_of_tower (Or.inr (by omega)))
      have hH_le : towerHeight φ Δ q h (j.1 + 1) ≤ 1 := by
        rw [towerHeight_def]; split_ifs <;> omega
      omega
    have hnot_mem := suspension_firstReturn_not_mem hφ1 hΔ_pos hq_pos hΔφ hφN hqκ hhκ hqφ
      hgcd_td j hs1 hsH
    have hidx : Fin.ofNat N (j.1 + 1) + Fin.ofNat N (s * κ) =
        Fin.ofNat N (((j.1 + 1) + s * κ) % N) := by
      ext
      rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_ofNat, ← Nat.add_mod, Nat.mod_mod]
    rw [hidx]
    refine le_antisymm (not_lt.mp fun hlt ↦ hnot_mem ?_) (hβ _).1
    have := (hβ_lt hφ_lt _).mp hlt
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ hN)] at this
    exact Finset.mem_Icc.mpr this
  have hstep0 : (φ + h * κ) % N = 0 := by
    simpa [hdef] using suspension_base_deficit_step_eq_zero hN hcons.2.1
  refine ⟨hΔ_pos, hΔ_lt, hq_pos, hqφ, hgcd_rb, hbij, hpos_Icc, fun j ↦ ?_, ?_, hstep0, ?_⟩
  · set H := towerHeight φ Δ q h (j.1 + 1); set σ := returnPerm φ Δ (j.1 + 1)
    have hH_pos : 1 ≤ H := towerHeight_pos hq_pos
    have hσ_lo : 1 ≤ σ := one_le_returnPerm hΔφ (by omega)
    have hσ_hi : σ ≤ φ := returnPerm_le hΔφ j.2
    have hret_fin : Fin.ofNat N (j.1 + 1) + Fin.ofNat N (H * κ) = Fin.ofNat N σ := by
      rw [← finOfInt_natCast, ← finOfInt_natCast, ← finOfInt_add]
      ext; simp only [finOfInt_val, Fin.val_ofNat, ← Int.natCast_add, ← Int.natCast_emod,
        Int.toNat_natCast]
      exact suspension_return_eq hqκ hhκ (j.1 + 1)
    refine ⟨fun t ↦ ?_, hσ_lo, hσ_hi, ?_⟩
    · have hpow := pow_mul_vertex_of_endpoint_path hcontacts (Fin.ofNat N (j.1 + 1)) t.1
        fun s hs1 hst ↦ hzero_tower j s hs1 (lt_of_le_of_lt hst t.2)
      rw [hpow]; congr 1; ext; simp [Fin.val_add, suspensionMap_apply, Nat.add_mod]
    · have hpow := pow_mul_vertex_of_return_path hcontacts (Fin.ofNat N (j.1 + 1)) hH_pos
        fun s hs1 hsH ↦ hzero_tower j s hs1 hsH
      dsimp only at hpow; rwa [hret_fin] at hpow
  · rcases Nat.eq_zero_or_pos h with rfl | hh_pos
    · have hb1 : recordMultiplier N κ 0 = 1 := recordMultiplier_zero N κ
      have hφN_eq : φ = N := by
        have hlin := hh_lin
        rw [Nat.cast_zero, zero_mul, zero_sub, hb1, Nat.cast_one, one_mul, neg_inj] at hlin
        exact_mod_cast hlin.symm
      have hN_fin : Fin.ofNat N N = 0 := by ext; simp
      rw [hφN_eq, pow_zero, one_mul, hN_fin]
    · have hφ_lt : φ < N := hφ_lt_of_tower (Or.inr hh_pos)
      let jφ : Fin φ := ⟨φ - 1, by omega⟩
      have hjφ_eq : jφ.1 + 1 = φ := Nat.sub_add_cancel hφ1
      have hHφ : towerHeight φ Δ q h (jφ.1 + 1) = q + h := by
        rw [hjφ_eq]; exact towerHeight_of_gt (by omega)
      have hzero_h : ∀ s : ℕ, 1 ≤ s → s ≤ h →
          β (Fin.ofNat N φ + Fin.ofNat N (s * κ)) = 0 := fun s hs1 hsh ↦ by
        simpa [hjφ_eq] using hzero_tower jφ s hs1 (by rw [hHφ]; omega)
      have hpow := pow_mul_vertex_of_endpoint_path hcontacts (Fin.ofNat N φ) h hzero_h
      have hfin0 : Fin.ofNat N φ + Fin.ofNat N (h * κ) = 0 := by
        ext; rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_zero, ← Nat.add_mod, hstep0]
      rwa [hfin0] at hpow
  · have hzero_q : ∀ s : ℕ, 1 ≤ s → s < q → β (0 + Fin.ofNat N (s * κ)) = 0 := fun s hs1 hsq ↦ by
      have hφ_lt : φ < N := hφ_lt_of_tower (Or.inl (by omega))
      let jφ : Fin φ := ⟨φ - 1, by omega⟩
      have hjφ_eq : jφ.1 + 1 = φ := Nat.sub_add_cancel hφ1
      have hHφ : towerHeight φ Δ q h (jφ.1 + 1) = q + h := by
        rw [hjφ_eq]; exact towerHeight_of_gt (by omega)
      have hz := hzero_tower jφ (h + s) (by omega) (by rw [hHφ]; omega)
      have heq_fin : Fin.ofNat N (jφ.1 + 1) + Fin.ofNat N ((h + s) * κ) =
          0 + Fin.ofNat N (s * κ) := by
        rw [hjφ_eq, zero_add, ← finOfInt_natCast, ← finOfInt_natCast, ← finOfInt_add]
        ext; simp only [finOfInt_val, Fin.val_ofNat, ← Int.natCast_add, ← Int.natCast_emod,
          Int.toNat_natCast]
        rw [add_mul, ← add_assoc, Nat.add_mod (φ + h * κ), hstep0, zero_add, Nat.mod_mod]
      rwa [← heq_fin]
    have hret_Δ : 0 + Fin.ofNat N (q * κ) = Fin.ofNat N Δ := by
      rw [zero_add]; ext; simp only [Fin.val_ofNat]
      have hq_mod : (q * κ) % N = Δ := by
        rw [← Int.ofNat_inj, Int.natCast_emod]
        have heqZ : ((q * κ : ℕ) : ℤ) = (Δ : ℤ) + ((recordMultiplier N κ h' -
            recordMultiplier N κ h : ℕ) : ℤ) * (N : ℤ) := by
          push_cast; linarith [hq_lin]
        rw [heqZ, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (Int.natCast_nonneg Δ) (Int.ofNat_lt.mpr (by omega))]
      rw [hq_mod, Nat.mod_eq_of_lt (by omega)]
    have hpow := pow_mul_vertex_of_return_path hcontacts 0 hq_pos hzero_q
    dsimp only at hpow; rwa [hret_Δ] at hpow

private lemma continuousAt_areaForm {z w : ℝ → ℂ}
    (hz : ContinuousAt z 0) (hw : ContinuousAt w 0) :
    ContinuousAt (fun τ ↦ Complex.orientation.areaForm (z τ) (w τ)) 0 := by
  simp_rw [complex_areaForm_explicit]
  exact ((Complex.continuous_re.continuousAt.comp hz).mul
      (Complex.continuous_im.continuousAt.comp hw)).sub
    ((Complex.continuous_im.continuousAt.comp hz).mul
      (Complex.continuous_re.continuousAt.comp hw))

private lemma invariant_hull_of_halfOpenSide {N : ℕ} [NeZero N] {ζ : ℂ}
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (F : ℂ ≃ᵃ[ℝ] ℂ) (hF : ∀ z : ℂ, F z = ζ * z)
    {κ : ℕ} {β : Fin N → ℝ} (hβ : ∀ i : Fin N, 0 ≤ β i ∧ β i < 1)
    (hcontacts : ∀ i : Fin N,
      ζ * poly (i - Fin.ofNat N κ) = β i • poly (i - 1) + (1 - β i) • poly i) :
    F '' poly.hull ℝ ⊆ poly.hull ℝ ∧
      ∀ k : Fin N, F (poly k) ∈ halfOpenSide poly (k + Fin.ofNat N κ) := by
  have hassign : ∀ k : Fin N, F (poly k) ∈ halfOpenSide poly (k + Fin.ofNat N κ) := by
    intro k
    let k' : Fin N := k + Fin.ofNat N κ
    have hne : poly (k' - 1) ≠ poly k' := by
      have h := hpoly.isWeaklyPosConvex.hasNondegenerateEdges (k' - 1)
      simpa [finRotate_apply] using h
    rw [mem_halfOpenSide_iff hne]
    refine ⟨β k', (hβ k').1, (hβ k').2, ?_⟩
    have hc := hcontacts k'
    rwa [show k' - Fin.ofNat N κ = k from add_sub_cancel_right k _, ← hF (poly k)] at hc
  have hF_inv : F '' poly.hull ℝ ⊆ poly.hull ℝ := by
    change ⇑F.toAffineMap '' poly.hull ℝ ⊆ poly.hull ℝ
    rw [Set.image_subset_iff, Polygon.hull_def]
    refine convexHull_min ?_ ((poly.convex_hull ℝ).affine_preimage F.toAffineMap)
    rintro _ ⟨k, rfl⟩
    exact halfOpenSide_subset_hull poly (k + Fin.ofNat N κ) (hassign k)
  exact ⟨hF_inv, hassign⟩

private lemma exposingLine_of_base {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (F : ℂ ≃ᵃ[ℝ] ℂ) (hF_inv : F '' poly.hull ℝ ⊆ poly.hull ℝ)
    {κ φ Δ q h : ℕ} (hq_pos : 0 < q)
    (hassign : ∀ k : Fin N, F (poly k) ∈ halfOpenSide poly (k + Fin.ofNat N κ))
    {β : Fin N → ℝ} (hβ_pos : ∀ m : ℕ, 1 ≤ m → m ≤ φ → 0 < β (Fin.ofNat N m))
    (hβ_lt1 : ∀ i : Fin N, β i < 1)
    (hret : ∀ j : Fin φ,
      let H := towerHeight φ Δ q h (j.1 + 1); let σ := returnPerm φ Δ (j.1 + 1)
      1 ≤ σ ∧ σ ≤ φ ∧
      F^[H] (poly (Fin.ofNat N (j.1 + 1))) =
        β (Fin.ofNat N σ) • poly (Fin.ofNat N σ - 1) +
          (1 - β (Fin.ofNat N σ)) • poly (Fin.ofNat N σ))
    {j : Fin φ} (hj : 1 ≤ j.1) :
    let H := towerHeight φ Δ q h (j.1 + 1)
    let s := Fin.ofNat N (returnPerm φ Δ (j.1 + 1))
    IsExposingLine (poly.hull ℝ)
      ((affineSpan ℝ {poly (s - 1), poly s}).comap (F ^ H).toAffineMap)
      (poly (Fin.ofNat N (j.1 + 1))) := by
  let j_prev : Fin φ := ⟨j.1 - 1, by omega⟩
  let t : ℕ := towerHeight φ Δ q h (j_prev.1 + 1)
  let H : ℕ := towerHeight φ Δ q h (j.1 + 1)
  have ht_pos : 1 ≤ t := towerHeight_pos hq_pos
  have hH_pos : 1 ≤ H := towerHeight_pos hq_pos
  have ht_le : t ≤ H := by
    dsimp [t, H, j_prev]; rw [towerHeight_def, towerHeight_def]
    split_ifs <;> omega
  obtain ⟨hσp1, hσpφ, hret_prev⟩ := hret j_prev
  obtain ⟨hσ1, hσφ, hret_curr⟩ := hret j
  let sp : Fin N := Fin.ofNat N (returnPerm φ Δ (j_prev.1 + 1))
  let s : Fin N := Fin.ofNat N (returnPerm φ Δ (j.1 + 1))
  have hopen_prev : F^[t] (poly (Fin.ofNat N (j.1 + 1) - 1)) ∈
      openSegment ℝ (poly (sp - 1)) (poly sp) := by
    rw [finOfNat_sub_one (a := j.1 + 1) (by omega),
      show j.1 + 1 - 1 = j_prev.1 + 1 by dsimp [j_prev]; omega, hret_prev]
    have hpos := hβ_pos _ hσp1 hσpφ
    exact ⟨β sp, 1 - β sp, hpos, sub_pos.mpr (hβ_lt1 sp), by ring, rfl⟩
  have hopen_curr : F^[H] (poly (Fin.ofNat N (j.1 + 1))) ∈
      openSegment ℝ (poly (s - 1)) (poly s) := by
    rw [hret_curr]
    have hpos := hβ_pos _ hσ1 hσφ
    exact ⟨β s, 1 - β s, hpos, sub_pos.mpr (hβ_lt1 s), by ring, rfl⟩
  exact boundary_persistence_exposingLine hN hpoly F hF_inv hassign hH_pos hopen_curr
    ⟨t, ht_pos, ht_le, not_mem_vertexSet_of_mem_openSegment hpoly hopen_prev⟩

private lemma non_final_edge_areaForm_pos {N ℓ : ℕ} [NeZero N] (hN4 : 4 ≤ N) (hℓ : 1 ≤ ℓ)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (k₀ : Fin N) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {e : Fin N}
    (he : e ≠ if ε = 1 then k₀ + finOfInt N (ε * (ℓ : ℤ))
      else k₀ + finOfInt N (ε * (ℓ + 1 : ℤ))) :
    0 < Complex.orientation.areaForm (poly (finRotate N e) - poly e)
      (C ⟨ℓ + 1, by omega⟩ - poly e) := by
  let eStar : Fin N := if ε = 1 then k₀ + finOfInt N (ε * (ℓ : ℤ))
    else k₀ + finOfInt N (ε * (ℓ + 1 : ℤ))
  have hseg : C ⟨ℓ + 1, by omega⟩ ∈ openSegment ℝ (poly eStar) (poly (finRotate N eStar)) := by
    have hC_end := hC ⟨ℓ + 1, by omega⟩ (by dsimp; omega)
    have hidx_eq : (⟨(⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)).1 - 1, by omega⟩ : Fin (ℓ + 2)) =
        ⟨ℓ, by omega⟩ := Fin.ext rfl
    rw [hidx_eq, chainVertex_def, chainVertex_def] at hC_end
    rcases hε with rfl | rfl
    · have he1 : eStar = k₀ + finOfInt N (1 * (ℓ : ℤ)) :=
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hrot1 : finRotate N eStar = k₀ + finOfInt N (1 * ((ℓ + 1 : ℕ) : ℤ)) := by
        rw [finRotate_apply, he1, show (1 : Fin N) = finOfInt N 1 from (finOfInt_one N).symm,
          add_assoc, ← finOfInt_add]; congr 2
      rw [hrot1, he1]; dsimp only at hC_end; exact hC_end
    · have he1 : eStar = k₀ + finOfInt N (-1 * ((ℓ + 1 : ℕ) : ℤ)) := by
        have h0 : eStar = k₀ + finOfInt N (-1 * (ℓ + 1 : ℤ)) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
        push_cast; exact h0
      have hrot1 : finRotate N eStar = k₀ + finOfInt N (-1 * (ℓ : ℤ)) := by
        rw [finRotate_apply, he1, show (1 : Fin N) = finOfInt N 1 from (finOfInt_one N).symm,
          add_assoc, ← finOfInt_add]; congr 2; push_cast; ring
      rw [hrot1, he1, openSegment_symm]; dsimp only at hC_end; exact hC_end
  obtain ⟨u, v, hu, hv, huv, hcomb⟩ := hseg
  have hnot_sub : (eStar ≠ e ∧ eStar ≠ finRotate N e) ∨
      (finRotate N eStar ≠ e ∧ finRotate N eStar ≠ finRotate N e) := by
    by_contra hnot
    push Not at hnot
    have h1 : eStar = finRotate N e := hnot.1 he.symm
    have hrot_ne : finRotate N eStar ≠ eStar := by
      rw [finRotate_apply]; exact TauCeti.add_one_ne_self (by omega) eStar
    have h2 : finRotate N eStar = e :=
      by_contra fun hne ↦ hrot_ne ((hnot.2 hne).trans h1.symm)
    have hadd2 : e + (1 + 1) = e := by
      calc e + (1 + 1) = (e + 1) + 1 := (add_assoc e 1 1).symm
        _ = finRotate N e + 1 := by rw [finRotate_apply]
        _ = eStar + 1 := by rw [← h1]
        _ = finRotate N eStar := by rw [← finRotate_apply]
        _ = e := h2
    have h20 : (1 + 1 : Fin N) = 0 := by
      simpa only [add_sub_cancel_left, sub_self] using congrArg (· - e) hadd2
    have hval := congrArg Fin.val h20
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < N),
      Nat.mod_eq_of_lt (by omega : 2 < N)] at hval
  let φ_e : ℂ → ℝ := fun z ↦
    Complex.orientation.areaForm (poly (finRotate N e) - poly e) (z - poly e)
  have hnn : ∀ k : Fin N, 0 ≤ φ_e (poly k) := fun k ↦ by
    have h := Polygon.mem_closedEdgeHalfPlane_iff.mp
      (hpoly.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane e k)
    simpa [φ_e, Polygon.edgeVec_def, vsub_eq_sub] using h
  have hpos_of_ne : ∀ k : Fin N, k ≠ e → k ≠ finRotate N e → 0 < φ_e (poly k) := fun k h1 h2 ↦ by
    have h := Polygon.mem_openEdgeHalfPlane_iff.mp (hpoly.vertex_mem_openEdgeHalfPlane e k h1 h2)
    simpa [φ_e, Polygon.edgeVec_def, vsub_eq_sub] using h
  have hval : φ_e (C ⟨ℓ + 1, by omega⟩) =
      u * φ_e (poly eStar) + v * φ_e (poly (finRotate N eStar)) := by
    dsimp [φ_e]; rw [← hcomb]
    have hsub : u • poly eStar + v • poly (finRotate N eStar) - poly e =
        u • (poly eStar - poly e) + v • (poly (finRotate N eStar) - poly e) := by
      calc u • poly eStar + v • poly (finRotate N eStar) - poly e
          = u • poly eStar + v • poly (finRotate N eStar) - (u + v) • poly e := by
            rw [huv, one_smul]
        _ = _ := by module
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change 0 < φ_e (C ⟨ℓ + 1, by omega⟩); rw [hval]
  rcases hnot_sub with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hpos_of_ne eStar h1 h2; have := hnn (finRotate N eStar); nlinarith
  · have := hpos_of_ne (finRotate N eStar) h1 h2; have := hnn eStar; nlinarith

private theorem no_skipping_contradiction {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hsat : ∀ Q : Set ℂ, Convex.IsPolytope Q → (interior Q).Nonempty → (ζ • Q) ⊆ Q →
      (Q.extremePoints ℝ).ncard ≤ N → ∀ u ∈ Q.extremePoints ℝ, ζ * u ∈ frontier Q)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    {κ φ h h' : ℕ} (hκ1 : 1 ≤ κ) (hκN : κ < N) (hφ1 : 1 ≤ φ) (hφN : φ ≤ N)
    {β : Fin N → ℝ} (hβ : ∀ i : Fin N, 0 ≤ β i ∧ β i < 1)
    (hcontacts : ∀ i : Fin N,
      ζ * poly (i - Fin.ofNat N κ) = β i • poly (i - 1) + (1 - β i) • poly i)
    (hβ_lt : φ < N → ∀ i : Fin N, 0 < β i ↔ 1 ≤ i.val ∧ i.val ≤ φ)
    (hβ_eq : φ = N → ∀ i : Fin N, 0 < β i)
    (hcons : ConsecutiveRecord N κ h h') (hdef : recordDeficit N κ h = φ)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓN : ℓ + 2 ≤ N)
    (h2ℓ : 2 * ℓ ≤ φ + 1)
    (k₀ : Fin N) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (C : Fin (ℓ + 2) → ℂ)
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    (L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ)
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (a : ℕ) (ha_pos : 1 ≤ a) (b₀ : Fin φ) (mIdx : Fin ℓ → Fin φ)
    (hmIdx_inj : Function.Injective mIdx) (hmIdx0 : mIdx ⟨0, by omega⟩ = b₀)
    (hb₀_H : towerHeight φ (φ - recordDeficit N κ h') (h' - h) h (b₀.1 + 1) = a)
    (hmIdx_vert : ∀ t : Fin ℓ,
      Fin.ofNat N ((mIdx t).1 + 1) = k₀ + finOfInt N (ε * (t.1 + 1 : ℤ)))
    (hFa0 : ζ ^ a * chainVertex poly k₀ ε (ℓ := ℓ) ⟨0, by omega⟩ = C ⟨ℓ, by omega⟩)
    (hFa1 : ζ ^ a * chainVertex poly k₀ ε (ℓ := ℓ) ⟨1, by omega⟩ = C ⟨ℓ + 1, by omega⟩)
    (kStar : ℕ)
    (hkStar_eq : returnPerm φ (φ - recordDeficit N κ h') (b₀.1 + 1) = kStar)
    (hmIdx_ret : ∀ t : Fin ℓ,
      (returnPerm φ (φ - recordDeficit N κ h') ((mIdx t).1 + 1) : ℤ) % (φ : ℤ) =
        ((kStar : ℤ) + ε * (t.1 : ℤ)) % (φ : ℤ))
    (hmIdx_L : ∀ t : Fin ℓ, 1 ≤ t.1 → ∀ z ∈ L ⟨t.1 + 1, by omega⟩,
      ζ ^ towerHeight φ (φ - recordDeficit N κ h') (h' - h) h ((mIdx t).1 + 1) * z ∈
        affineSpan ℝ ({poly (Fin.ofNat N (returnPerm φ (φ - recordDeficit N κ h')
          ((mIdx t).1 + 1)) - 1),
          poly (Fin.ofNat N (returnPerm φ (φ - recordDeficit N κ h')
            ((mIdx t).1 + 1)))} : Set ℂ))
    (sideOf : Fin (ℓ + 2) → ℕ)
    (hsideOf_cong : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      (sideOf i : ℤ) % (φ : ℤ) = ((kStar : ℤ) - ε * ((ℓ + 1 - i.1 : ℕ) : ℤ)) % (φ : ℤ))
    (hsideOf_C : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      C i = β (Fin.ofNat N (sideOf i)) • poly (Fin.ofNat N (sideOf i) - 1) +
        (1 - β (Fin.ofNat N (sideOf i))) • poly (Fin.ofNat N (sideOf i)))
    (hfix0 : ∃ j₀ : Fin φ, j₀ ∉ Set.range mIdx ∧
      ∃ t₀ : Fin (towerHeight φ (φ - recordDeficit N κ h') (h' - h) h (j₀.1 + 1)),
        suspensionMap N κ φ (φ - recordDeficit N κ h') (h' - h) h (by omega) ⟨j₀, t₀⟩ = k₀)
    (hfixLast : ∃ jL : Fin φ, jL ∉ Set.range mIdx ∧
      ∃ tL : Fin (towerHeight φ (φ - recordDeficit N κ h') (h' - h) h (jL.1 + 1)),
        suspensionMap N κ φ (φ - recordDeficit N κ h') (h' - h) h (by omega) ⟨jL, tL⟩ =
          k₀ + finOfInt N (ε * (ℓ + 1 : ℤ)))
    (hnonJ_endpoints : ∀ s : ℕ, 1 ≤ s → s ≤ φ → s ≠ kStar →
      (∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ → s ≠ sideOf i) →
      let s' := Fin.ofNat N s
      ((∃ j₁ : Fin φ, j₁ ∉ Set.range mIdx ∧
        ∃ t₁ : Fin (towerHeight φ (φ - recordDeficit N κ h') (h' - h) h (j₁.1 + 1)),
          suspensionMap N κ φ (φ - recordDeficit N κ h') (h' - h) h (by omega)
            ⟨j₁, t₁⟩ = s' - 1) ∧
       (∃ j₂ : Fin φ, j₂ ∉ Set.range mIdx ∧
        ∃ t₂ : Fin (towerHeight φ (φ - recordDeficit N κ h') (h' - h) h (j₂.1 + 1)),
          suspensionMap N κ φ (φ - recordDeficit N κ h') (h' - h) h (by omega) ⟨j₂, t₂⟩ = s')) ∨
      ({s' - 1, s'} : Set (Fin N)) = {k₀, k₀ + finOfInt N ε}) :
    False := by
  classical
  set q := h' - h
  set Δ := φ - recordDeficit N κ h'
  obtain ⟨hΔ_pos, hΔ_lt, hq_pos, _, _, hbij, hβ_pos, htowers, _, _, _⟩ :=
    complex_tower_data hκ1 hκN hφ1 hφN hcons hdef hβ hcontacts hβ_lt hβ_eq
  obtain ⟨F, hF, hF_iter, hF_pow, hF_img⟩ := mulLeft_affineEquiv_apply hζ
  let Λ₁ := chainLambda poly k₀ ε ℓ
  let K := chainTargetLine C
  have hΛ₁ : Module.finrank ℝ Λ₁.direction = 1 := finrank_chainLambda hℓN hpoly k₀ hε
  have hK : Module.finrank ℝ K.direction = 1 := finrank_chainTargetLine hℓ hℓN hpoly k₀ hε hC
  have hX1_mem : chainVertex poly k₀ ε ⟨1, by omega⟩ ∈ Λ₁ := right_mem_affineSpan_pair ℝ _ _
  have hX0_mem : chainVertex poly k₀ ε ⟨0, by omega⟩ ∈ Λ₁ := left_mem_affineSpan_pair ℝ _ _
  have hX1 : homogLift (chainVertex poly k₀ ε ⟨1, by omega⟩) ∈ projLine Λ₁ :=
    (mem_projLine_homogLift_iff hΛ₁ _).mp hX1_mem
  have hX0 : homogLift (chainVertex poly k₀ ε ⟨0, by omega⟩) ∈ projLine Λ₁ :=
    (mem_projLine_homogLift_iff hΛ₁ _).mp hX0_mem
  have hFa : ∀ z : ℂ, z ∈ Λ₁ ↔ (F ^ a) z ∈ K := by
    intro z
    dsimp [Λ₁, K]
    rw [chainLambda_def, chainTargetLine_def, mem_affineSpan_pair_iff_exists_lineMap_eq,
      mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      rw [hF_pow, hF_iter, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
        ← hFa0, ← hFa1]
      simp only [Complex.real_smul]; ring
    · rintro ⟨t, ht⟩
      refine ⟨t, (F ^ a).injective ?_⟩
      rw [← ht, hF_pow, hF_iter, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
        ← hFa0, ← hFa1]
      simp only [Complex.real_smul]; ring
  let S : projLine Λ₁ ≃ₗ[ℝ] projLine K := affineEquivToProjEquiv hΛ₁ hK (F ^ a) hFa
  have hS1 : IsFiniteProjPoint (S ⟨homogLift (chainVertex poly k₀ ε ⟨1, by omega⟩), hX1⟩)
      (C ⟨ℓ + 1, by omega⟩) := by
    have hp := isFiniteProjPoint_affineEquivToProjEquiv hΛ₁ hK (F ^ a) hFa
      (isFiniteProjPoint_homogLift _ hX1)
    rwa [hF_pow, hF_iter, hFa1] at hp
  have hS0 : IsFiniteProjPoint (S ⟨homogLift (chainVertex poly k₀ ε ⟨0, by omega⟩), hX0⟩)
      (C ⟨ℓ, by omega⟩) := by
    have hp := isFiniteProjPoint_affineEquivToProjEquiv hΛ₁ hK (F ^ a) hFa
      (isFiniteProjPoint_homogLift _ hX0)
    rwa [hF_pow, hF_iter, hFa0] at hp
  let X_t := chainTraj hℓ hℓN hpoly k₀ hε hC hL S
  obtain ⟨hX_at0, _, hX_smooth, ⟨_, _, _, _, _, _, hlocal⟩, _, _, _, hwin⟩ :=
    chain_holonomy hℓ hℓN hpoly k₀ hε hC hL S hX1 hX0 hS1 hS0
  let e : (j : Fin φ) × Fin (towerHeight φ Δ q h (j.1 + 1)) ≃ Fin N :=
    Equiv.ofBijective (suspensionMap N κ φ Δ q h (by omega)) hbij
  have he_apply : ∀ p, e p = suspensionMap N κ φ Δ q h (by omega) p := fun _ ↦ rfl
  let movedBase : ℝ → Fin φ → ℂ := fun τ j ↦
    if hj : ∃ t : Fin ℓ, mIdx t = j then X_t ⟨hj.choose.1 + 1, by omega⟩ τ
    else poly (Fin.ofNat N (j.1 + 1))
  have hmB_at_mIdx : ∀ (τ : ℝ) (t : Fin ℓ),
      movedBase τ (mIdx t) = X_t ⟨t.1 + 1, by omega⟩ τ := by
    intro τ t; dsimp [movedBase]
    split_ifs with hex
    · congr 2; exact congrArg (· + 1) (congrArg Fin.val (hmIdx_inj hex.choose_spec))
    · exact absurd ⟨t, rfl⟩ hex
  have hmB_at_not : ∀ (τ : ℝ) {j : Fin φ}, j ∉ Set.range mIdx →
      movedBase τ j = poly (Fin.ofNat N (j.1 + 1)) := by
    intro τ j hj; dsimp [movedBase]
    split_ifs with hex
    · exact absurd ⟨hex.choose, hex.choose_spec⟩ hj
    · rfl
  have hmB0 : ∀ j : Fin φ, movedBase 0 j = poly (Fin.ofNat N (j.1 + 1)) := by
    intro j; by_cases hj : ∃ t : Fin ℓ, mIdx t = j
    · obtain ⟨t, rfl⟩ := hj
      rw [hmB_at_mIdx]
      dsimp only [X_t]
      rw [hX_at0, chainVertex_def]
      dsimp only; push_cast; rw [← hmIdx_vert]
    · exact hmB_at_not 0 (by simpa [Set.mem_range] using hj)
  have hmB_cont : ∀ j : Fin φ, ContinuousAt (movedBase · j) 0 := by
    intro j; by_cases hj : ∃ t : Fin ℓ, mIdx t = j
    · obtain ⟨t, rfl⟩ := hj
      have hfun : (fun τ ↦ movedBase τ (mIdx t)) = fun τ ↦ X_t ⟨t.1 + 1, by omega⟩ τ :=
        funext fun τ ↦ hmB_at_mIdx τ t
      rw [hfun]; exact (hX_smooth _).1
    · have hfun : (fun τ ↦ movedBase τ j) = fun _ ↦ poly (Fin.ofNat N (j.1 + 1)) :=
        funext fun τ ↦ hmB_at_not τ (by simpa [Set.mem_range] using hj)
      rw [hfun]; exact continuousAt_const
  let movedVert : ℝ → Fin N → ℂ := fun τ k ↦ F^[((e.symm k).2).1] (movedBase τ (e.symm k).1)
  have hmv0 : ∀ k : Fin N, movedVert 0 k = poly k := by
    intro k; dsimp [movedVert]; rw [hmB0, hF_iter, (htowers (e.symm k).1).1 (e.symm k).2]
    rw [← he_apply, e.apply_symm_apply]
  have hmv_cont : ∀ k : Fin N, ContinuousAt (movedVert · k) 0 := by
    intro k
    have hfun : (fun τ ↦ movedVert τ k) =
        fun τ ↦ ζ ^ ((e.symm k).2).1 * movedBase τ (e.symm k).1 :=
      funext fun τ ↦ hF_iter _ _
    rw [hfun]; exact continuousAt_const.mul (hmB_cont (e.symm k).1)
  have hmv_of_not : ∀ (τ : ℝ) {k : Fin N}, (e.symm k).1 ∉ Set.range mIdx →
      movedVert τ k = poly k := by
    intro τ k hk; dsimp [movedVert]; rw [hmB_at_not τ hk, hF_iter]
    rw [(htowers (e.symm k).1).1 (e.symm k).2, ← he_apply, e.apply_symm_apply]
  have hmv_chain : ∀ (τ : ℝ) (i : Fin (ℓ + 2)),
      movedVert τ (k₀ + finOfInt N (ε * (i.1 : ℤ))) = X_t i τ := by
    intro τ i
    by_cases hi0 : i.1 = 0
    · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hieq]; simp only [Nat.cast_zero, mul_zero, finOfInt_zero, add_zero]
      obtain ⟨j₀, hj₀, t₀, ht₀⟩ := hfix0
      have hsymm : e.symm k₀ = ⟨j₀, t₀⟩ := e.symm_apply_eq.mpr ht₀.symm
      dsimp only [X_t]
      rw [hmv_of_not τ (by rw [hsymm]; exact hj₀), chainTraj_zero_idx, chainVertex_def]
      simp
    · by_cases hiL : i.1 = ℓ + 1
      · have hieq : i = ⟨ℓ + 1, by omega⟩ := Fin.ext hiL
        rw [hieq]
        obtain ⟨jL, hjL, tL, htL⟩ := hfixLast
        have hsymm : e.symm (k₀ + finOfInt N (ε * ((ℓ + 1 : ℕ) : ℤ))) = ⟨jL, tL⟩ :=
          e.symm_apply_eq.mpr htL.symm
        dsimp only [X_t]
        rw [hmv_of_not τ (by rw [hsymm]; exact hjL), chainTraj_last_idx, chainVertex_def]
      · let t : Fin ℓ := ⟨i.1 - 1, by omega⟩
        have ht_succ : t.1 + 1 = i.1 := by dsimp [t]; omega
        have he_eq : e ⟨mIdx t, ⟨0, towerHeight_pos hq_pos⟩⟩ =
            k₀ + finOfInt N (ε * (i.1 : ℤ)) := by
          rw [he_apply]; ext
          simp only [suspensionMap_apply, zero_mul, add_zero]
          have hfin := hmIdx_vert t
          have hi_int : (t.1 : ℤ) + 1 = (i.1 : ℤ) := by exact_mod_cast ht_succ
          rw [hi_int] at hfin
          simpa [Fin.val_ofNat] using congrArg Fin.val hfin
        have hsymm : e.symm (k₀ + finOfInt N (ε * (i.1 : ℤ))) =
            ⟨mIdx t, ⟨0, towerHeight_pos hq_pos⟩⟩ := e.symm_apply_eq.mpr he_eq.symm
        dsimp [movedVert]; rw [hsymm]; dsimp only
        rw [Function.iterate_zero_apply, hmB_at_mIdx]
        congr 1; exact Fin.ext ht_succ
  have hsp_ev : ∀ᶠ τ in nhds (0 : ℝ),
      (⟨movedVert τ⟩ : Polygon ℂ N).IsStrictlyPosConvex Complex.orientation := by
    have hpairs : ∀ᶠ τ in nhds (0 : ℝ), ∀ p : Fin N × Fin N,
        p.2 ≠ p.1 → p.2 ≠ finRotate N p.1 →
        0 < Complex.orientation.areaForm
          (movedVert τ (finRotate N p.1) - movedVert τ p.1)
          (movedVert τ p.2 - movedVert τ p.1) := by
      rw [Filter.eventually_all]
      rintro ⟨i, k⟩
      by_cases hik : k ≠ i ∧ k ≠ finRotate N i
      · have hcont := continuousAt_areaForm
          ((hmv_cont (finRotate N i)).sub (hmv_cont i)) ((hmv_cont k).sub (hmv_cont i))
        have h0 : 0 < Complex.orientation.areaForm
            (movedVert 0 (finRotate N i) - movedVert 0 i)
            (movedVert 0 k - movedVert 0 i) := by
          rw [hmv0, hmv0, hmv0]
          have h := Polygon.mem_openEdgeHalfPlane_iff.mp
            (hpoly.vertex_mem_openEdgeHalfPlane i k hik.1 hik.2)
          simpa [Polygon.edgeVec_def, vsub_eq_sub] using h
        filter_upwards [hcont.eventually (isOpen_Ioi.mem_nhds h0)] with τ hτ _ _
        exact hτ
      · exact Filter.Eventually.of_forall fun _ h1 h2 ↦ (hik ⟨h1, h2⟩).elim
    filter_upwards [hpairs] with τ hτ
    rw [Polygon.isStrictlyPosConvex_iff]
    refine ⟨by omega, fun i k h1 h2 ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
    exact hτ (i, k) h1 h2
  have hCtarget_cont : ContinuousAt (chainTarget C) 0 := by
    have hfun : chainTarget C = fun τ ↦ (1 - τ) • C ⟨ℓ + 1, by omega⟩ + τ • C ⟨ℓ, by omega⟩ :=
      funext fun τ ↦ by rw [chainTarget_def, AffineMap.lineMap_apply_module]
    rw [hfun]
    exact ((continuousAt_const.sub continuousAt_id).smul continuousAt_const).add
      (continuousAt_id.smul continuousAt_const)
  let eStar : Fin N := if ε = 1 then k₀ + finOfInt N (ε * (ℓ : ℤ))
    else k₀ + finOfInt N (ε * (ℓ + 1 : ℤ))
  have htarget_ev : ∀ᶠ τ in nhds (0 : ℝ), ∀ eIdx : Fin N, eIdx ≠ eStar →
      0 < Complex.orientation.areaForm (movedVert τ (finRotate N eIdx) - movedVert τ eIdx)
        (chainTarget C τ - movedVert τ eIdx) := by
    rw [Filter.eventually_all]
    intro eIdx
    by_cases he : eIdx = eStar
    · exact Filter.Eventually.of_forall fun _ hne ↦ (hne he).elim
    · have hcont := continuousAt_areaForm
        ((hmv_cont (finRotate N eIdx)).sub (hmv_cont eIdx)) (hCtarget_cont.sub (hmv_cont eIdx))
      have h0 : 0 < Complex.orientation.areaForm
          (movedVert 0 (finRotate N eIdx) - movedVert 0 eIdx)
          (chainTarget C 0 - movedVert 0 eIdx) := by
        rw [hmv0, hmv0, chainTarget_zero]
        exact non_final_edge_areaForm_pos hN4 (by omega) hpoly k₀ hε hC he
      filter_upwards [hcont.eventually (isOpen_Ioi.mem_nhds h0)] with τ hτ _
      exact hτ
  have hnonJ_ev : ∀ᶠ τ in nhds (0 : ℝ), ∀ j : Fin φ,
      let s := returnPerm φ Δ (j.1 + 1); let s' := Fin.ofNat N s
      s ≠ kStar → (∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ → s ≠ sideOf i) →
      F^[towerHeight φ Δ q h (j.1 + 1)] (movedBase τ j) ∈
        openSegment ℝ (movedVert τ (s' - 1)) (movedVert τ s') := by
    rw [Filter.eventually_all]
    intro j
    set s := returnPerm φ Δ (j.1 + 1)
    set H := towerHeight φ Δ q h (j.1 + 1)
    set s' := Fin.ofNat N s
    by_cases hcond : s ≠ kStar ∧ ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ → s ≠ sideOf i
    · have hs_lo : 1 ≤ s := one_le_returnPerm hΔ_lt.le (by omega)
      have hs_hi : s ≤ φ := returnPerm_le hΔ_lt.le j.2
      have hne0 : movedVert 0 (s' - 1) ≠ movedVert 0 s' := by
        rw [hmv0, hmv0]
        have h := hpoly.isWeaklyPosConvex.hasNondegenerateEdges (s' - 1)
        simpa [finRotate_apply] using h
      have hz0 :
          F^[H] (movedBase 0 j) ∈ openSegment ℝ (movedVert 0 (s' - 1)) (movedVert 0 s') := by
        rw [hmB0, hmv0, hmv0, hF_iter, (htowers j).2.2.2]
        exact ⟨β s', 1 - β s', hβ_pos s hs_lo hs_hi, sub_pos.mpr (hβ s').2, by ring, rfl⟩
      have hz_cont : ContinuousAt (fun τ ↦ F^[H] (movedBase τ j)) 0 := by
        have hfun : (fun τ ↦ F^[H] (movedBase τ j)) = fun τ ↦ ζ ^ H * movedBase τ j :=
          funext fun τ ↦ hF_iter H _
        rw [hfun]; exact continuousAt_const.mul (hmB_cont j)
      let Ls : AffineSubspace ℝ ℂ := affineSpan ℝ ({poly (s' - 1), poly s'} : Set ℂ)
      have hLs_dim : Module.finrank ℝ Ls.direction = 1 :=
        affineSpan_finrank_pair_of_ne (by simpa [hmv0] using hne0)
      have hcol : ∀ᶠ τ in nhds (0 : ℝ),
          F^[H] (movedBase τ j) ∈
            affineSpan ℝ ({movedVert τ (s' - 1), movedVert τ s'} : Set ℂ) := by
        have hAB_Ls : ∀ᶠ τ in nhds (0 : ℝ),
            movedVert τ (s' - 1) ∈ Ls ∧ movedVert τ s' ∈ Ls := by
          rcases hnonJ_endpoints s hs_lo hs_hi hcond.1 hcond.2 with
            ⟨⟨j₁, hj₁, t₁, ht₁⟩, ⟨j₂, hj₂, t₂, ht₂⟩⟩ | hpair_eq
          · refine Filter.Eventually.of_forall fun τ ↦ ⟨?_, ?_⟩
            · rw [hmv_of_not τ (by rw [e.symm_apply_eq.mpr ht₁.symm]; exact hj₁)]
              exact left_mem_affineSpan_pair ℝ _ _
            · rw [hmv_of_not τ (by rw [e.symm_apply_eq.mpr ht₂.symm]; exact hj₂)]
              exact right_mem_affineSpan_pair ℝ _ _
          · have hLs_eq : Ls = Λ₁ := by
              dsimp only [Ls, Λ₁]
              rw [chainLambda_def, ← Set.image_pair poly (s' - 1) s', hpair_eq, Set.image_pair,
                chainVertex_def, chainVertex_def]
              simp
            filter_upwards [hlocal] with τ hloc
            have hX1_in : X_t ⟨1, by omega⟩ τ ∈ Ls := hLs_eq ▸ hloc.1
            have hX0_in : X_t ⟨0, by omega⟩ τ ∈ Ls := by
              dsimp only [X_t]; rw [chainTraj_zero_idx]; exact hLs_eq ▸ hX0_mem
            have hmem_pair : ∀ m ∈ ({s' - 1, s'} : Set (Fin N)), movedVert τ m ∈ Ls := by
              intro m hm
              rw [hpair_eq] at hm
              rcases hm with rfl | rfl
              · have hmv := hmv_chain τ ⟨0, by omega⟩
                simp only [Nat.cast_zero, mul_zero, finOfInt_zero, add_zero] at hmv
                exact hmv.symm ▸ hX0_in
              · have hmv := hmv_chain τ ⟨1, by omega⟩
                simp only [Nat.cast_one, mul_one] at hmv
                exact hmv.symm ▸ hX1_in
            exact ⟨hmem_pair _ (Set.mem_insert _ _), hmem_pair _ (Set.mem_insert_of_mem _ rfl)⟩
        have hAB_ne : ∀ᶠ τ in nhds (0 : ℝ), movedVert τ (s' - 1) ≠ movedVert τ s' := by
          have hne_ev :=
            ((hmv_cont (s' - 1)).sub (hmv_cont s')).eventually_ne (sub_ne_zero.mpr hne0)
          filter_upwards [hne_ev] with τ hτ; exact sub_ne_zero.mp hτ
        have hz_Ls : ∀ᶠ τ in nhds (0 : ℝ), F^[H] (movedBase τ j) ∈ Ls := by
          by_cases hj_in : ∃ t : Fin ℓ, mIdx t = j
          · obtain ⟨t, rfl⟩ := hj_in
            have ht_ne0 : t.1 ≠ 0 := by
              intro h0
              have ht0 : t = ⟨0, by omega⟩ := Fin.ext h0
              have hs_eq : s = kStar := by
                dsimp [s]; rw [ht0, hmIdx0, hkStar_eq]
              exact hcond.1 hs_eq
            filter_upwards [hlocal] with τ hloc
            have hmemL := (hloc.2.2.2.2 ⟨t.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
            rw [hmB_at_mIdx, hF_iter]
            exact hmIdx_L t (Nat.pos_of_ne_zero ht_ne0) _ hmemL
          · refine Filter.Eventually.of_forall fun τ ↦ ?_
            rw [hmB_at_not τ hj_in, hF_iter, (htowers j).2.2.2]
            exact Ls.convex.segment_subset (left_mem_affineSpan_pair ℝ _ _)
              (right_mem_affineSpan_pair ℝ _ _)
              ⟨β s', 1 - β s', (hβ s').1, sub_nonneg.mpr (hβ s').2.le, by ring, rfl⟩
        filter_upwards [hAB_Ls, hAB_ne, hz_Ls] with τ hAB hne hz_in
        rwa [affineSpan_pair_eq_of_mem_finrank_one hLs_dim hAB.1 hAB.2 hne]
      have hseg := eventually_mem_openSegment_on_line (hmv_cont (s' - 1)) (hmv_cont s') hz_cont
        hne0 hz0 hcol
      filter_upwards [hseg] with τ hτ
      exact fun _ _ ↦ hτ
    · exact Filter.Eventually.of_forall fun _ h1 h2 ↦ (hcond ⟨h1, h2⟩).elim
  have hcomb_ev : ∀ᶠ τ in nhds (0 : ℝ),
      (⟨movedVert τ⟩ : Polygon ℂ N).IsStrictlyPosConvex Complex.orientation ∧
      (∀ eIdx : Fin N, eIdx ≠ eStar →
        0 < Complex.orientation.areaForm (movedVert τ (finRotate N eIdx) - movedVert τ eIdx)
          (chainTarget C τ - movedVert τ eIdx)) ∧
      (∀ j : Fin φ,
        let s := returnPerm φ Δ (j.1 + 1); let s' := Fin.ofNat N s
        s ≠ kStar → (∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ → s ≠ sideOf i) →
        F^[towerHeight φ Δ q h (j.1 + 1)] (movedBase τ j) ∈
          openSegment ℝ (movedVert τ (s' - 1)) (movedVert τ s')) := by
    filter_upwards [hsp_ev, htarget_ev, hnonJ_ev] with τ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hcomb_ev
  obtain ⟨τ, hτ_Ioo, _, _, harea_pos, hτ_Λ, _, hτ_S, hτ_L⟩ := hwin δ hδ_pos
  have hτ_ball : τ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hτ_Ioo
  obtain ⟨hpoly_τ, htarget_τ, hnonJ_τ⟩ := hball hτ_ball
  let poly_τ : Polygon ℂ N := ⟨movedVert τ⟩
  have hFa_X1 : F^[a] (X_t ⟨1, by omega⟩ τ) = chainTarget C τ := by
    have h1 : homogLift (X_t ⟨1, by omega⟩ τ) ∈ projLine Λ₁ :=
      (mem_projLine_homogLift_iff hΛ₁ _).mp hτ_Λ
    have hfp1 := hτ_S h1
    have hfp2 := isFiniteProjPoint_affineEquivToProjEquiv hΛ₁ hK (F ^ a) hFa
      (isFiniteProjPoint_homogLift _ h1)
    have huniq := hfp2.unique hfp1
    rwa [hF_pow] at huniq
  have hY_int : chainTarget C τ ∈ interior (poly_τ.hull ℝ) := by
    rw [hpoly_τ.interior_hull_eq_iInter_openEdgeHalfPlane, Set.mem_iInter]
    intro eIdx
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
    by_cases he : eIdx = eStar
    · subst he
      rcases hε with rfl | rfl
      · have he_eq : eStar = k₀ + finOfInt N (1 * (ℓ : ℤ)) := rfl
        have hrot_eq : finRotate N eStar = k₀ + finOfInt N (1 * ((ℓ + 1 : ℕ) : ℤ)) := by
          rw [finRotate_apply, he_eq, show (1 : Fin N) = finOfInt N 1 from (finOfInt_one N).symm,
            add_assoc, ← finOfInt_add]; congr 2
        have hm1 : poly_τ eStar = X_t ⟨ℓ, by omega⟩ τ := by
          change movedVert τ eStar = _; rw [he_eq]; exact hmv_chain τ ⟨ℓ, by omega⟩
        have hm2 : poly_τ (finRotate N eStar) =
            chainVertex poly k₀ 1 (ℓ := ℓ) ⟨ℓ + 1, by omega⟩ := by
          change movedVert τ (finRotate N eStar) = _
          rw [hrot_eq, hmv_chain τ ⟨ℓ + 1, by omega⟩]
          dsimp only [X_t]; exact chainTraj_last_idx _ _ _ _ _ _ _ _ _
        rw [hm1, hm2]; simpa using harea_pos
      · have he_eq : eStar = k₀ + finOfInt N (-1 * ((ℓ + 1 : ℕ) : ℤ)) := rfl
        have hrot_eq : finRotate N eStar = k₀ + finOfInt N (-1 * (ℓ : ℤ)) := by
          rw [finRotate_apply, he_eq, show (1 : Fin N) = finOfInt N 1 from (finOfInt_one N).symm,
            add_assoc, ← finOfInt_add]; congr 2; push_cast; ring
        have hm1 : poly_τ eStar = chainVertex poly k₀ (-1) (ℓ := ℓ) ⟨ℓ + 1, by omega⟩ := by
          change movedVert τ eStar = _
          rw [he_eq, hmv_chain τ ⟨ℓ + 1, by omega⟩]
          dsimp only [X_t]; exact chainTraj_last_idx _ _ _ _ _ _ _ _ _
        have hm2 : poly_τ (finRotate N eStar) = X_t ⟨ℓ, by omega⟩ τ := by
          change movedVert τ (finRotate N eStar) = _
          rw [hrot_eq]; exact hmv_chain τ ⟨ℓ, by omega⟩
        rw [hm1, hm2]
        have hswap : Complex.orientation.areaForm
            (X_t ⟨ℓ, by omega⟩ τ - chainVertex poly k₀ (-1) (ℓ := ℓ) ⟨ℓ + 1, by omega⟩)
            (chainTarget C τ - chainVertex poly k₀ (-1) (ℓ := ℓ) ⟨ℓ + 1, by omega⟩) =
            (-1 : ℝ) * Complex.orientation.areaForm
              (chainVertex poly k₀ (-1) (ℓ := ℓ) ⟨ℓ + 1, by omega⟩ - X_t ⟨ℓ, by omega⟩ τ)
              (chainTarget C τ - X_t ⟨ℓ, by omega⟩ τ) := by
          simp only [complex_areaForm_explicit, Complex.sub_re, Complex.sub_im]; ring
        rw [hswap]; simpa only [Int.cast_neg, Int.cast_one] using harea_pos
    · exact htarget_τ eIdx he
  have hP_inv : (ζ • poly_τ.hull ℝ) ⊆ poly_τ.hull ℝ := by
    rw [← hF_img]
    change ⇑F.toAffineMap '' poly_τ.hull ℝ ⊆ poly_τ.hull ℝ
    rw [Set.image_subset_iff, Polygon.hull_def]
    refine convexHull_min ?_ ((poly_τ.convex_hull ℝ).affine_preimage F.toAffineMap)
    rintro _ ⟨k, rfl⟩
    change F (movedVert τ k) ∈ poly_τ.hull ℝ
    have hseg_hull : ∀ {p q : Fin N} {z : ℂ},
        z ∈ openSegment ℝ (poly_τ p) (poly_τ q) → z ∈ poly_τ.hull ℝ :=
      fun {p q z} ⟨u, v, hu, hv, huv, hxy⟩ ↦
        (poly_τ.convex_hull ℝ).segment_subset
          (poly_τ.apply_mem_hull ℝ p) (poly_τ.apply_mem_hull ℝ q) ⟨u, v, hu.le, hv.le, huv, hxy⟩
    let j : Fin φ := (e.symm k).1
    let t : Fin (towerHeight φ Δ q h (j.1 + 1)) := (e.symm k).2
    have hFk : F (movedVert τ k) = F^[t.1 + 1] (movedBase τ j) := by
      dsimp [movedVert]; simp only [hF, hF_iter]; dsimp only [j, t]; ring
    rw [hFk]
    by_cases ht_lt : t.1 + 1 < towerHeight φ Δ q h (j.1 + 1)
    · let p' : (j' : Fin φ) × Fin (towerHeight φ Δ q h (j'.1 + 1)) := ⟨j, ⟨t.1 + 1, ht_lt⟩⟩
      have hmv_p' : movedVert τ (e p') = F^[t.1 + 1] (movedBase τ j) := by
        dsimp [movedVert]; rw [e.symm_apply_apply]; simp only [hF, hF_iter]; dsimp only [p']; ring
      rw [← hmv_p']
      exact poly_τ.apply_mem_hull ℝ (e p')
    · have ht_eq : t.1 + 1 = towerHeight φ Δ q h (j.1 + 1) := by
        have := t.isLt; omega
      rw [ht_eq]
      set s := returnPerm φ Δ (j.1 + 1)
      set H := towerHeight φ Δ q h (j.1 + 1)
      set s' := Fin.ofNat N s
      by_cases hs_star : s = kStar
      · have hj_eq : j = b₀ := by
          have hret_eq : returnPerm φ Δ (j.1 + 1) = returnPerm φ Δ (b₀.1 + 1) :=
            hs_star.trans hkStar_eq.symm
          have := j.isLt; have := b₀.isLt
          have hv := returnPerm_injOn hΔ_lt.le (by omega) (by omega) (by omega) (by omega) hret_eq
          exact Fin.ext (by omega)
        have hH_a : H = a := by dsimp [H]; rw [hj_eq, hb₀_H]
        have hmB_b₀ : movedBase τ j = X_t ⟨1, by omega⟩ τ := by
          rw [hj_eq, ← hmIdx0, hmB_at_mIdx]
        rw [hH_a, hmB_b₀, hFa_X1]
        exact interior_subset hY_int
      · by_cases hs_J : ∃ i : Fin (ℓ + 2), 2 ≤ i.1 ∧ i.1 ≤ ℓ ∧ s = sideOf i
        · obtain ⟨i, hi2, hiℓ, hsi⟩ := hs_J
          have hj_not : j ∉ Set.range mIdx := by
            rintro ⟨t', ht'⟩
            have hret := hmIdx_ret t'
            rw [ht'] at hret
            have hcong := hsideOf_cong i hi2 hiℓ
            rw [← hsi] at hcong
            have hdisj := network_disjointness h2ℓ hε (kStar := (kStar : ℤ))
              t'.isLt (by omega : 1 ≤ ℓ + 1 - i.1) (by omega : ℓ + 1 - i.1 < ℓ)
            exact hdisj (hret.symm.trans hcong)
          have hC_eq : F^[H] (movedBase τ j) = C i := by
            have hsi' : returnPerm φ (φ - recordDeficit N κ h') (j.1 + 1) = sideOf i := hsi
            rw [hmB_at_not τ hj_not, hF_iter, (htowers j).2.2.2, hsi']
            exact (hsideOf_C i hi2 hiℓ).symm
          rw [hC_eq]
          have hCi := (hτ_L i hi2 hiℓ).2
          change C i ∈ openSegment ℝ (X_t ⟨i.1 - 1, by omega⟩ τ) (X_t i τ) at hCi
          rw [← hmv_chain τ i, ← hmv_chain τ ⟨i.1 - 1, by omega⟩] at hCi
          exact hseg_hull hCi
        · have hs_not_J : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ → s ≠ sideOf i :=
            fun i hi2 hiℓ heq ↦ hs_J ⟨i, hi2, hiℓ, heq⟩
          exact hseg_hull (hnonJ_τ j hs_star hs_not_J)
  obtain ⟨hQ_poly, hQ_int, hQ_ext, hQ_card⟩ := isPolytope_hull_of_isStrictlyPosConvex hpoly_τ
  let p_last : (j : Fin φ) × Fin (towerHeight φ Δ q h (j.1 + 1)) :=
    ⟨b₀, ⟨a - 1, by rw [hb₀_H]; omega⟩⟩
  let k_last : Fin N := e p_last
  have hk_ext : poly_τ k_last ∈ (poly_τ.hull ℝ).extremePoints ℝ := by
    rw [hQ_ext]; exact poly_τ.apply_mem_vertexSet k_last
  have hk_fr : ζ * poly_τ k_last ∈ frontier (poly_τ.hull ℝ) :=
    hsat (poly_τ.hull ℝ) hQ_poly hQ_int hP_inv (le_of_eq hQ_card) _ hk_ext
  have hk_eq : ζ * poly_τ k_last = chainTarget C τ := by
    have hmv_last : poly_τ k_last = F^[a - 1] (movedBase τ b₀) := by
      change movedVert τ (e p_last) = _; dsimp [movedVert]; rw [e.symm_apply_apply]
    have hmB_b₀ : movedBase τ b₀ = X_t ⟨1, by omega⟩ τ := by
      rw [← hmIdx0, hmB_at_mIdx]
    rw [hmv_last, hF_iter, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha_pos,
      ← hF_iter, hmB_b₀, hFa_X1]
  exact hk_fr.2 (hk_eq.symm ▸ hY_int)
where
  affineSpan_finrank_pair_of_ne {a b : ℂ} (hab : a ≠ b) :
      Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℂ)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)

/-- **No-skipping theorem (`thm:no-skipping`)**: under the boundary-contact saturation condition
on all invariant polytopes with at most `N` vertices and `gcd N κ < φ`, consecutive record
deficits satisfy `Δ = φ - recordDeficit N κ h' = 1`. -/
theorem no_skipping {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) {ζ : ℂ}
    (hsat : ∀ Q : Set ℂ, Convex.IsPolytope Q → (interior Q).Nonempty → (ζ • Q) ⊆ Q →
      (Q.extremePoints ℝ).ncard ≤ N → ∀ u ∈ Q.extremePoints ℝ, ζ * u ∈ frontier Q)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    {κ φ h h' : ℕ} (hκ1 : 1 ≤ κ) (hκN : κ < N) (hφ1 : 1 ≤ φ) (hφN : φ ≤ N)
    {β : Fin N → ℝ} (hβ : ∀ i : Fin N, 0 ≤ β i ∧ β i < 1)
    (hcontacts : ∀ i : Fin N,
      ζ * poly (i - Fin.ofNat N κ) = β i • poly (i - 1) + (1 - β i) • poly i)
    (hβ_lt : φ < N → ∀ i : Fin N, 0 < β i ↔ 1 ≤ i.val ∧ i.val ≤ φ)
    (hβ_eq : φ = N → ∀ i : Fin N, 0 < β i)
    (hcons : ConsecutiveRecord N κ h h') (hdef : recordDeficit N κ h = φ)
    (_hgcd_lt : Nat.gcd N κ < φ) :
    φ - recordDeficit N κ h' = 1 := by
  by_contra hΔ_ne
  set q := h' - h
  set Δ := φ - recordDeficit N κ h'
  have hζ : ζ ≠ 0 := zeta_ne_zero hN4 hpoly hβ hcontacts
  obtain ⟨hΔ_pos, hΔ_lt, hq_pos, _, _, _, hβ_pos, htowers, hφ_ret, hstep0, h0_ret⟩ :=
    complex_tower_data hκ1 hκN hφ1 hφN hcons hdef hβ hcontacts hβ_lt hβ_eq
  obtain ⟨F, hF, hF_iter, hF_pow, _⟩ := mulLeft_affineEquiv_apply hζ
  obtain ⟨hF_inv, hassign⟩ := invariant_hull_of_halfOpenSide hpoly F hF hβ hcontacts
  have hret : ∀ j : Fin φ,
      let H := towerHeight φ Δ q h (j.1 + 1); let σ := returnPerm φ Δ (j.1 + 1)
      1 ≤ σ ∧ σ ≤ φ ∧
      F^[H] (poly (Fin.ofNat N (j.1 + 1))) =
        β (Fin.ofNat N σ) • poly (Fin.ofNat N σ - 1) +
          (1 - β (Fin.ofNat N σ)) • poly (Fin.ofNat N σ) := fun j ↦ by
    obtain ⟨_, h1, h2, h3⟩ := htowers j
    exact ⟨h1, h2, by rw [hF_iter]; exact h3⟩
  have hsusp0 : ∀ j : Fin φ,
      suspensionMap N κ φ Δ q h (by omega) ⟨j, ⟨0, towerHeight_pos hq_pos⟩⟩ =
        Fin.ofNat N (j.1 + 1) := fun j ↦ by
    ext; simp [suspensionMap_apply]
  have hΔ_ge2 : 2 ≤ Δ := by omega
  by_cases hcase : 2 * Δ ≤ φ + 1
  · have hℓN : Δ + 2 ≤ N := by omega
    let sideOf : Fin (Δ + 2) → ℕ := fun i ↦ i.1
    let C : Fin (Δ + 2) → ℂ := fun i ↦
      β (Fin.ofNat N i.1) • poly (Fin.ofNat N i.1 - 1) +
        (1 - β (Fin.ofNat N i.1)) • poly (Fin.ofNat N i.1)
    have hC : ∀ i : Fin (Δ + 2), 2 ≤ i.1 →
        C i ∈ openSegment ℝ (chainVertex poly 0 1 (⟨i.1 - 1, by omega⟩ : Fin (Δ + 2)))
          (chainVertex poly 0 1 i) := by
      intro i hi2
      rw [chainVertex_def, chainVertex_def, zero_add, zero_add, one_mul, one_mul,
        finOfInt_natCast, finOfInt_natCast]
      change C i ∈ openSegment ℝ (poly (Fin.ofNat N (i.1 - 1))) (poly (Fin.ofNat N i.1))
      rw [← finOfNat_sub_one (by omega)]
      exact ⟨β (Fin.ofNat N i.1), 1 - β (Fin.ofNat N i.1),
        hβ_pos i.1 (by omega) (by omega), sub_pos.mpr (hβ _).2, by ring, rfl⟩
    let L : Fin (Δ + 2) → AffineSubspace ℝ ℂ := fun i ↦
      if hi : 2 ≤ i.1 ∧ i.1 ≤ Δ then
        (affineSpan ℝ ({poly (Fin.ofNat N (returnPerm φ Δ i.1) - 1),
          poly (Fin.ofNat N (returnPerm φ Δ i.1))} : Set ℂ)).comap
          (F ^ towerHeight φ Δ q h i.1).toAffineMap
      else ⊤
    have hL : ∀ i : Fin (Δ + 2), 2 ≤ i.1 → i.1 ≤ Δ →
        IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly 0 1 i) := by
      intro i hi2 hiΔ
      dsimp only [L]
      split_ifs with h_if
      · let j : Fin φ := ⟨i.1 - 1, by omega⟩
        have hj_eq : j.1 + 1 = i.1 := by dsimp [j]; omega
        have hexp := exposingLine_of_base (by omega) hpoly F hF_inv hq_pos hassign hβ_pos
          (fun s ↦ (hβ s).2) hret (j := j) (by dsimp [j]; omega)
        rw [hj_eq] at hexp
        rwa [chainVertex_def, zero_add, one_mul, finOfInt_natCast]
      · exact absurd ⟨hi2, hiΔ⟩ h_if
    let b₀ : Fin φ := ⟨0, by omega⟩
    let mIdx : Fin Δ → Fin φ := fun t ↦ ⟨t.1, by omega⟩
    have hmIdx_inj : Function.Injective mIdx := fun x y hxy ↦
      Fin.ext (congrArg Fin.val hxy : (mIdx x).1 = (mIdx y).1)
    have hb₀_H : towerHeight φ Δ q h (b₀.1 + 1) = q :=
      towerHeight_of_le (by dsimp [b₀]; omega)
    have hmIdx_vert : ∀ t : Fin Δ,
        Fin.ofNat N ((mIdx t).1 + 1) = 0 + finOfInt N ((1 : ℤ) * (t.1 + 1 : ℤ)) := fun t ↦ by
      rw [zero_add, one_mul, ← finOfInt_natCast]; congr 1
    have hFa0 : ζ ^ q * chainVertex poly 0 1 (ℓ := Δ) ⟨0, by omega⟩ = C ⟨Δ, by omega⟩ := by
      rw [chainVertex_def, zero_add]; simp only [Nat.cast_zero, mul_zero, finOfInt_zero]
      exact h0_ret
    have hFa1 :
        ζ ^ q * chainVertex poly 0 1 (ℓ := Δ) ⟨1, by omega⟩ = C ⟨Δ + 1, by omega⟩ := by
      rw [chainVertex_def, zero_add]; dsimp only; rw [Nat.cast_one, mul_one, finOfInt_one]
      have h1_fin : (1 : Fin N) = Fin.ofNat N 1 :=
        (finOfInt_one N).symm.trans (finOfInt_natCast N 1)
      have htw := (htowers b₀).2.2.2
      have hσ_eq : returnPerm φ Δ (b₀.1 + 1) = Δ + 1 := by
        rw [returnPerm_of_le (by dsimp [b₀]; omega)]; dsimp [b₀]; omega
      rw [hb₀_H, hσ_eq] at htw
      dsimp [b₀] at htw
      simpa [h1_fin, C] using htw
    let kStar := Δ + 1
    have hkStar_eq : returnPerm φ Δ (b₀.1 + 1) = kStar := by
      rw [returnPerm_of_le (by dsimp [b₀]; omega)]; dsimp [b₀, kStar]; omega
    have hmIdx_ret : ∀ t : Fin Δ,
        (returnPerm φ Δ ((mIdx t).1 + 1) : ℤ) % (φ : ℤ) =
          ((kStar : ℤ) + (1 : ℤ) * (t.1 : ℤ)) % (φ : ℤ) := fun t ↦ by
      dsimp [mIdx, kStar]; rw [returnPerm_def]; split_ifs
      · push_cast; congr 1; ring
      · exact Int.modEq_iff_dvd.mpr ⟨1, by omega⟩
    have hmIdx_L : ∀ t : Fin Δ, 1 ≤ t.1 → ∀ z ∈ L ⟨t.1 + 1, by omega⟩,
        ζ ^ towerHeight φ Δ q h ((mIdx t).1 + 1) * z ∈
          affineSpan ℝ ({poly (Fin.ofNat N (returnPerm φ Δ ((mIdx t).1 + 1)) - 1),
            poly (Fin.ofNat N (returnPerm φ Δ ((mIdx t).1 + 1)))} : Set ℂ) := by
      intro t ht1 z hz
      dsimp only [L] at hz
      split_ifs at hz with h_if
      · rw [AffineSubspace.mem_comap] at hz
        change (F ^ towerHeight φ Δ q h (t.1 + 1)) z ∈ _ at hz
        rw [hF_pow, hF_iter] at hz; exact hz
      · exact absurd ⟨by omega, by omega⟩ h_if
    have hsideOf_cong : ∀ i : Fin (Δ + 2), 2 ≤ i.1 → i.1 ≤ Δ →
        (sideOf i : ℤ) % (φ : ℤ) =
          ((kStar : ℤ) - (1 : ℤ) * ((Δ + 1 - i.1 : ℕ) : ℤ)) % (φ : ℤ) := by
      intro i hi2 hiΔ; dsimp [sideOf, kStar]
      congr 1; omega
    have hfix0 : ∃ j₀ : Fin φ, j₀ ∉ Set.range mIdx ∧
        ∃ t₀ : Fin (towerHeight φ Δ q h (j₀.1 + 1)),
          suspensionMap N κ φ Δ q h (by omega) ⟨j₀, t₀⟩ = 0 := by
      let j₀ : Fin φ := ⟨φ - 1, by omega⟩
      have hj₀_not : j₀ ∉ Set.range mIdx := by
        rintro ⟨t, ht⟩; have ht_lt := t.isLt
        have hval := congrArg Fin.val ht; dsimp [mIdx, j₀] at hval; omega
      have hH_j₀ : towerHeight φ Δ q h (j₀.1 + 1) = q + h :=
        towerHeight_of_gt (by dsimp [j₀]; omega)
      refine ⟨j₀, hj₀_not, ⟨h, by rw [hH_j₀]; omega⟩, ?_⟩
      ext; simpa [suspensionMap_apply, j₀, Nat.sub_add_cancel hφ1] using hstep0
    have hfixLast : ∃ jL : Fin φ, jL ∉ Set.range mIdx ∧
        ∃ tL : Fin (towerHeight φ Δ q h (jL.1 + 1)),
          suspensionMap N κ φ Δ q h (by omega) ⟨jL, tL⟩ =
            0 + finOfInt N ((1 : ℤ) * (Δ + 1 : ℤ)) := by
      let jL : Fin φ := ⟨Δ, hΔ_lt⟩
      have hjL_not : jL ∉ Set.range mIdx := by
        rintro ⟨t, ht⟩; have ht_lt := t.isLt
        have hval := congrArg Fin.val ht; dsimp [mIdx, jL] at hval; omega
      refine ⟨jL, hjL_not, ⟨0, towerHeight_pos hq_pos⟩, ?_⟩
      rw [hsusp0, zero_add, one_mul, ← finOfInt_natCast]; congr 1
    have hnonJ_endpoints : ∀ s : ℕ, 1 ≤ s → s ≤ φ → s ≠ kStar →
        (∀ i : Fin (Δ + 2), 2 ≤ i.1 → i.1 ≤ Δ → s ≠ sideOf i) →
        let s' := Fin.ofNat N s
        ((∃ j₁ : Fin φ, j₁ ∉ Set.range mIdx ∧
          ∃ t₁ : Fin (towerHeight φ Δ q h (j₁.1 + 1)),
            suspensionMap N κ φ Δ q h (by omega) ⟨j₁, t₁⟩ = s' - 1) ∧
         (∃ j₂ : Fin φ, j₂ ∉ Set.range mIdx ∧
          ∃ t₂ : Fin (towerHeight φ Δ q h (j₂.1 + 1)),
            suspensionMap N κ φ Δ q h (by omega) ⟨j₂, t₂⟩ = s')) ∨
        ({s' - 1, s'} : Set (Fin N)) = {0, 0 + finOfInt N 1} := by
      intro s hs1 hsφ hsk hnotJ s'
      by_cases hs_one : s = 1
      · right; subst hs_one
        have hs1' : s' = 1 := Fin.ext (by simp [s'])
        rw [hs1', sub_self, zero_add, finOfInt_one]
      · have hs_ge : Δ + 2 ≤ s := by
          by_contra hlt
          exact hnotJ ⟨s, by omega⟩ (by dsimp; omega) (by dsimp; omega) rfl
        left; constructor
        · let j₁ : Fin φ := ⟨s - 2, by omega⟩
          have hj₁ : j₁ ∉ Set.range mIdx := by
            rintro ⟨t, ht⟩; have ht_lt := t.isLt
            have hval := congrArg Fin.val ht; dsimp [mIdx, j₁] at hval; omega
          refine ⟨j₁, hj₁, ⟨0, towerHeight_pos hq_pos⟩, ?_⟩
          rw [hsusp0, show j₁.1 + 1 = s - 1 by dsimp [j₁]; omega, finOfNat_sub_one hs1]
        · let j₂ : Fin φ := ⟨s - 1, by omega⟩
          have hj₂ : j₂ ∉ Set.range mIdx := by
            rintro ⟨t, ht⟩; have ht_lt := t.isLt
            have hval := congrArg Fin.val ht; dsimp [mIdx, j₂] at hval; omega
          refine ⟨j₂, hj₂, ⟨0, towerHeight_pos hq_pos⟩, ?_⟩
          rw [hsusp0, show j₂.1 + 1 = s by dsimp [j₂]; omega]
    exact no_skipping_contradiction hN4 hζ hsat hpoly hκ1 hκN hφ1 hφN hβ hcontacts hβ_lt hβ_eq
      hcons hdef hΔ_ge2 hℓN hcase 0 (Or.inl rfl) C hC L hL q hq_pos b₀ mIdx hmIdx_inj rfl
      hb₀_H hmIdx_vert hFa0 hFa1 kStar hkStar_eq hmIdx_ret hmIdx_L sideOf hsideOf_cong
      (fun _ _ _ ↦ rfl) hfix0 hfixLast hnonJ_endpoints
  · have hΔ_ge3 : 3 ≤ Δ := by omega
    have hφ_ge4 : 4 ≤ φ := by omega
    set ℓ := φ - Δ + 1
    have hℓ : 2 ≤ ℓ := by omega
    have hℓN : ℓ + 2 ≤ N := by omega
    have h2ℓ : 2 * ℓ ≤ φ + 1 := by omega
    let k₀ : Fin N := Fin.ofNat N φ
    have hcv_eq : ∀ i : Fin (ℓ + 2),
        chainVertex poly k₀ (-1) i = poly (Fin.ofNat N (φ - i.1)) := fun i ↦ by
      have hi := i.isLt
      rw [chainVertex_def]; dsimp only [k₀]
      rw [← finOfInt_natCast, ← finOfInt_add, ← finOfInt_natCast]
      congr 2; omega
    let sideOf : Fin (ℓ + 2) → ℕ := fun i ↦ φ - i.1 + 1
    let C : Fin (ℓ + 2) → ℂ := fun i ↦
      β (Fin.ofNat N (sideOf i)) • poly (Fin.ofNat N (sideOf i) - 1) +
        (1 - β (Fin.ofNat N (sideOf i))) • poly (Fin.ofNat N (sideOf i))
    have hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
        C i ∈ openSegment ℝ (chainVertex poly k₀ (-1) (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
          (chainVertex poly k₀ (-1) i) := by
      intro i hi2
      have hi := i.isLt
      rw [hcv_eq, hcv_eq, openSegment_symm]
      have h1 : φ - (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)).1 = sideOf i := by
        dsimp [sideOf]; omega
      have h2 : Fin.ofNat N (φ - i.1) = Fin.ofNat N (sideOf i) - 1 := by
        rw [finOfNat_sub_one (by dsimp [sideOf]; omega)]; congr 1
      rw [h1, h2]
      exact ⟨β (Fin.ofNat N (sideOf i)), 1 - β (Fin.ofNat N (sideOf i)),
        hβ_pos (sideOf i) (by dsimp [sideOf]; omega) (by dsimp [sideOf]; omega),
        sub_pos.mpr (hβ _).2, by ring, rfl⟩
    let L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ := fun i ↦
      if hi : 2 ≤ i.1 ∧ i.1 ≤ ℓ then
        (affineSpan ℝ ({poly (Fin.ofNat N (returnPerm φ Δ (φ - i.1)) - 1),
          poly (Fin.ofNat N (returnPerm φ Δ (φ - i.1)))} : Set ℂ)).comap
          (F ^ towerHeight φ Δ q h (φ - i.1)).toAffineMap
      else ⊤
    have hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
        IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ (-1) i) := by
      intro i hi2 hiℓ
      dsimp only [L]
      split_ifs with h_if
      · let j : Fin φ := ⟨φ - 1 - i.1, by omega⟩
        have hj_eq : j.1 + 1 = φ - i.1 := by dsimp [j]; omega
        have hexp := exposingLine_of_base (by omega) hpoly F hF_inv hq_pos hassign hβ_pos
          (fun s ↦ (hβ s).2) hret (j := j) (by dsimp [j]; omega)
        rw [hj_eq] at hexp
        rwa [hcv_eq]
      · exact absurd ⟨hi2, hiℓ⟩ h_if
    let a := q + h
    have ha_pos : 1 ≤ a := by omega
    let b₀ : Fin φ := ⟨φ - 2, by omega⟩
    let mIdx : Fin ℓ → Fin φ := fun t ↦ ⟨φ - 2 - t.1, by omega⟩
    have hmIdx_inj : Function.Injective mIdx := fun x y hxy ↦ by
      have hx := x.isLt; have hy := y.isLt
      have hval := congrArg Fin.val hxy; dsimp [mIdx] at hval; exact Fin.ext (by omega)
    have hb₀_H : towerHeight φ Δ q h (b₀.1 + 1) = a :=
      towerHeight_of_gt (by dsimp [b₀]; omega)
    have hmIdx_vert : ∀ t : Fin ℓ,
        Fin.ofNat N ((mIdx t).1 + 1) = k₀ + finOfInt N ((-1 : ℤ) * (t.1 + 1 : ℤ)) := fun t ↦ by
      have ht := t.isLt
      dsimp only [k₀, mIdx]
      rw [← finOfInt_natCast, ← finOfInt_natCast, ← finOfInt_add]; congr 1; omega
    have hFa0 : ζ ^ a * chainVertex poly k₀ (-1) (ℓ := ℓ) ⟨0, by omega⟩ = C ⟨ℓ, by omega⟩ := by
      rw [hcv_eq]; dsimp only [a]
      change ζ ^ (q + h) * poly (Fin.ofNat N (φ - 0)) = C ⟨ℓ, by omega⟩
      rw [Nat.sub_zero, pow_add, mul_assoc, hφ_ret, h0_ret]
      have hs_eq : sideOf ⟨ℓ, by omega⟩ = Δ := by dsimp only [sideOf]; omega
      dsimp only [C]; rw [hs_eq]
    have hFa1 :
        ζ ^ a * chainVertex poly k₀ (-1) (ℓ := ℓ) ⟨1, by omega⟩ = C ⟨ℓ + 1, by omega⟩ := by
      rw [hcv_eq]; dsimp only [a]
      change ζ ^ (q + h) * poly (Fin.ofNat N (φ - 1)) = C ⟨ℓ + 1, by omega⟩
      have htw := (htowers b₀).2.2.2
      have hσ_eq : returnPerm φ Δ (b₀.1 + 1) = Δ - 1 := by
        rw [returnPerm_of_gt (by dsimp [b₀]; omega)]; dsimp [b₀]; omega
      rw [hb₀_H, hσ_eq] at htw
      have hb_eq : b₀.1 + 1 = φ - 1 := by dsimp only [b₀]; omega
      rw [hb_eq] at htw
      have hs_eq : sideOf ⟨ℓ + 1, by omega⟩ = Δ - 1 := by dsimp only [sideOf]; omega
      dsimp only [C]; rw [hs_eq]; exact htw
    let kStar := Δ - 1
    have hkStar_eq : returnPerm φ Δ (b₀.1 + 1) = kStar := by
      rw [returnPerm_of_gt (by dsimp [b₀]; omega)]; dsimp [b₀, kStar]; omega
    have hmIdx_ret : ∀ t : Fin ℓ,
        (returnPerm φ Δ ((mIdx t).1 + 1) : ℤ) % (φ : ℤ) =
          ((kStar : ℤ) + (-1 : ℤ) * (t.1 : ℤ)) % (φ : ℤ) := fun t ↦ by
      have ht := t.isLt
      dsimp [mIdx, kStar]
      rw [returnPerm_of_gt (by omega),
        show φ - 2 - t.1 + 1 + Δ - φ = Δ - 1 - t.1 by omega]
      congr 1; omega
    have hmIdx_L : ∀ t : Fin ℓ, 1 ≤ t.1 → ∀ z ∈ L ⟨t.1 + 1, by omega⟩,
        ζ ^ towerHeight φ Δ q h ((mIdx t).1 + 1) * z ∈
          affineSpan ℝ ({poly (Fin.ofNat N (returnPerm φ Δ ((mIdx t).1 + 1)) - 1),
            poly (Fin.ofNat N (returnPerm φ Δ ((mIdx t).1 + 1)))} : Set ℂ) := by
      intro t ht1 z hz
      have ht_lt := t.isLt
      dsimp only [L] at hz
      split_ifs at hz with h_if
      · have hm_eq : (mIdx t).1 + 1 = φ - (t.1 + 1) := by dsimp [mIdx]; omega
        rw [AffineSubspace.mem_comap] at hz
        change (F ^ towerHeight φ Δ q h (φ - (t.1 + 1))) z ∈ _ at hz
        rw [← hm_eq, hF_pow, hF_iter] at hz; exact hz
      · exact absurd ⟨by omega, by omega⟩ h_if
    have hsideOf_cong : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
        (sideOf i : ℤ) % (φ : ℤ) =
          ((kStar : ℤ) - (-1 : ℤ) * ((ℓ + 1 - i.1 : ℕ) : ℤ)) % (φ : ℤ) := by
      intro i hi2 hiℓ; dsimp [sideOf, kStar]
      congr 1; omega
    have hfix0 : ∃ j₀ : Fin φ, j₀ ∉ Set.range mIdx ∧
        ∃ t₀ : Fin (towerHeight φ Δ q h (j₀.1 + 1)),
          suspensionMap N κ φ Δ q h (by omega) ⟨j₀, t₀⟩ = k₀ := by
      let j₀ : Fin φ := ⟨φ - 1, by omega⟩
      have hj₀_not : j₀ ∉ Set.range mIdx := by
        rintro ⟨t, ht⟩
        have hval := congrArg Fin.val ht; dsimp [mIdx, j₀] at hval; omega
      refine ⟨j₀, hj₀_not, ⟨0, towerHeight_pos hq_pos⟩, ?_⟩
      rw [hsusp0, show j₀.1 + 1 = φ by dsimp [j₀]; omega]
    have hfixLast : ∃ jL : Fin φ, jL ∉ Set.range mIdx ∧
        ∃ tL : Fin (towerHeight φ Δ q h (jL.1 + 1)),
          suspensionMap N κ φ Δ q h (by omega) ⟨jL, tL⟩ =
            k₀ + finOfInt N ((-1 : ℤ) * (ℓ + 1 : ℤ)) := by
      let jL : Fin φ := ⟨Δ - 3, by omega⟩
      have hjL_not : jL ∉ Set.range mIdx := by
        rintro ⟨t, ht⟩; have ht_lt := t.isLt
        have hval := congrArg Fin.val ht; dsimp [mIdx, jL] at hval; omega
      refine ⟨jL, hjL_not, ⟨0, towerHeight_pos hq_pos⟩, ?_⟩
      rw [hsusp0]; dsimp only [k₀, jL]
      rw [← finOfInt_natCast, ← finOfInt_natCast, ← finOfInt_add]; congr 1; omega
    have hnonJ_endpoints : ∀ s : ℕ, 1 ≤ s → s ≤ φ → s ≠ kStar →
        (∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ → s ≠ sideOf i) →
        let s' := Fin.ofNat N s
        ((∃ j₁ : Fin φ, j₁ ∉ Set.range mIdx ∧
          ∃ t₁ : Fin (towerHeight φ Δ q h (j₁.1 + 1)),
            suspensionMap N κ φ Δ q h (by omega) ⟨j₁, t₁⟩ = s' - 1) ∧
         (∃ j₂ : Fin φ, j₂ ∉ Set.range mIdx ∧
          ∃ t₂ : Fin (towerHeight φ Δ q h (j₂.1 + 1)),
            suspensionMap N κ φ Δ q h (by omega) ⟨j₂, t₂⟩ = s')) ∨
        ({s' - 1, s'} : Set (Fin N)) = {k₀, k₀ + finOfInt N (-1)} := by
      intro s hs1 hsφ hsk hnotJ s'
      by_cases hsφ_eq : s = φ
      · right; subst hsφ_eq
        have hs1' : s' = k₀ := rfl
        have hs0' : s' - 1 = k₀ + finOfInt N (-1) := by
          dsimp only [s', k₀]
          rw [finOfNat_sub_one hφ1, ← finOfInt_natCast, ← finOfInt_natCast, ← finOfInt_add]
          congr 1; omega
        rw [hs1', hs0', Set.pair_comm]
      · have hs_le : s ≤ Δ - 2 := by
          by_contra hgt
          exact hnotJ ⟨φ + 1 - s, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            (by dsimp [sideOf]; omega)
        left; constructor
        · by_cases hs1_eq : s = 1
          · subst hs1_eq
            have hs0' : s' - 1 = 0 := by
              have hs1' : s' = 1 := Fin.ext (by simp [s'])
              rw [hs1', sub_self]
            let j₁ : Fin φ := ⟨φ - 1, by omega⟩
            have hj₁ : j₁ ∉ Set.range mIdx := by
              rintro ⟨t, ht⟩
              have hval := congrArg Fin.val ht; dsimp [mIdx, j₁] at hval; omega
            have hH_j₁ : towerHeight φ Δ q h (j₁.1 + 1) = q + h :=
              towerHeight_of_gt (by dsimp [j₁]; omega)
            refine ⟨j₁, hj₁, ⟨h, by rw [hH_j₁]; omega⟩, ?_⟩
            rw [hs0']; ext; simpa [suspensionMap_apply, j₁, Nat.sub_add_cancel hφ1] using hstep0
          · let j₁ : Fin φ := ⟨s - 2, by omega⟩
            have hj₁ : j₁ ∉ Set.range mIdx := by
              rintro ⟨t, ht⟩; have ht_lt := t.isLt
              have hval := congrArg Fin.val ht; dsimp [mIdx, j₁] at hval; omega
            refine ⟨j₁, hj₁, ⟨0, towerHeight_pos hq_pos⟩, ?_⟩
            rw [hsusp0, show j₁.1 + 1 = s - 1 by dsimp [j₁]; omega, finOfNat_sub_one hs1]
        · let j₂ : Fin φ := ⟨s - 1, by omega⟩
          have hj₂ : j₂ ∉ Set.range mIdx := by
            rintro ⟨t, ht⟩; have ht_lt := t.isLt
            have hval := congrArg Fin.val ht; dsimp [mIdx, j₂] at hval; omega
          refine ⟨j₂, hj₂, ⟨0, towerHeight_pos hq_pos⟩, ?_⟩
          rw [hsusp0, show j₂.1 + 1 = s by dsimp [j₂]; omega]
    exact no_skipping_contradiction hN4 hζ hsat hpoly hκ1 hκN hφ1 hφN hβ hcontacts hβ_lt hβ_eq
      hcons hdef hℓ hℓN h2ℓ k₀ (Or.inr rfl) C hC L hL a ha_pos b₀ mIdx hmIdx_inj rfl
      hb₀_H hmIdx_vert hFa0 hFa1 kStar hkStar_eq hmIdx_ret hmIdx_L sideOf hsideOf_cong
      (fun _ _ _ ↦ rfl) hfix0 hfixLast hnonJ_endpoints

end Papers.arxiv_2609_26058
