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
public import Papers.arxiv_2609_26058.PolygonCriterion
public import Papers.arxiv_2609_26058.Saturation
public import Papers.arxiv_2609_26058.ProjectiveHolonomy
public import Papers.arxiv_2609_26058.ReturnArithmetic
public import Papers.arxiv_2609_26058.SideAssignment
public import Papers.arxiv_2609_26058.ContactInterchange
public import PaperLib.Geometry.Polygon.Convex.Basic

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cyclic Normal Form and Interval Record Decomposition

This module formalizes Section 2.4 (`prop:interval`, `eq:record`, `eq:lift`) of *A proof of the
Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`), building on `ContactInterchange`,
`SideAssignment`, and `ReturnArithmetic`:

* `exists_cyclic_normal_contact_polygon`: produces a branch-and-area-minimizing strictly
  positively convex polygon with cyclic shift `1 ≤ κ < N`, half-open side contact weights
  `β i ∈ [0, 1)`, and lifted real arguments `Φ` and `θζ`.
* `branch_interval_normal_form`: cyclically relabels vertices so that the positive contact weights
  `0 < β i` form a single initial block `{1, ..., φ}` (or all of `Fin N` when `φ = N`), with
  `Nat.gcd N κ ≤ φ` and record time `h` realizing `recordDeficit N κ h = φ`.

All declarations live in `namespace Papers.arxiv_2609_26058` under standard Lean axioms.
-/

public section

open scoped ComplexConjugate Pointwise
open Matrix

namespace Papers.arxiv_2609_26058

attribute [local instance] Complex.finrank_real_complex_fact

private lemma fin_ofNat_succ (N : ℕ) [NeZero N] (k : ℕ) :
    Fin.ofNat N (k + 1) = Fin.ofNat N k + 1 := by
  rw [← finOfInt_natCast, Nat.cast_add, Nat.cast_one, finOfInt_add, finOfInt_natCast,
    finOfInt_one]

private lemma fin_one_add_ofNat_eq_sub {N : ℕ} [NeZero N]
    (t φ : ℕ) (i : Fin N) (h : (1 + t + φ) % N = i.val) :
    (1 : Fin N) + Fin.ofNat N t = i - Fin.ofNat N φ := by
  apply eq_sub_of_add_eq
  ext
  rw [Fin.val_add, Fin.val_add, Fin.val_one' (n := N), Fin.val_ofNat, Fin.val_ofNat,
    ← Nat.add_mod 1 t N, ← Nat.add_mod (1 + t) φ N]
  exact h

private lemma fin_one_ne_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) : (1 : Fin N) ≠ 0 := by
  intro h; have hv := congrArg Fin.val h
  rw [Fin.val_one' (n := N), Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma fin_sub_one_ne {N : ℕ} [NeZero N] (hN : 2 ≤ N) (a : Fin N) : a - 1 ≠ a :=
  fun h ↦ fin_one_ne_zero hN (by have := congrArg (fun x ↦ a - x) h; simpa using this)

private lemma fin_add_one_ne {N : ℕ} [NeZero N] (hN : 2 ≤ N) (a : Fin N) : a + 1 ≠ a :=
  fun h ↦ fin_one_ne_zero hN (by have := congrArg (fun x ↦ x - a) h; simpa using this)

/-! ### Section 1: Cyclic Normal Contact Polygon and Continued Arguments -/

private lemma isStrictlyPosConvex_shift {N : ℕ} [NeZero N] {poly : Polygon ℂ N}
    (hsp : poly.IsStrictlyPosConvex Complex.orientation) (s : Fin N) :
    (⟨fun k ↦ poly (k + s)⟩ : Polygon ℂ N).IsStrictlyPosConvex Complex.orientation ∧
      (⟨fun k ↦ poly (k + s)⟩ : Polygon ℂ N).hull ℝ = poly.hull ℝ := by
  let poly' : Polygon ℂ N := ⟨fun k ↦ poly (k + s)⟩
  have hsp' : poly'.IsStrictlyPosConvex Complex.orientation := by
    refine ⟨hsp.three_le, fun i k hki hkj ↦ ?_⟩
    rw [finRotate_apply] at hkj
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, finRotate_apply, vsub_eq_sub,
      vsub_eq_sub]
    change 0 < Complex.orientation.areaForm (poly (i + 1 + s) - poly (i + s))
      (poly (k + s) - poly (i + s))
    rw [add_right_comm i 1 s]
    simpa [Polygon.edgeVec_def, finRotate_apply, vsub_eq_sub] using
      Polygon.mem_openEdgeHalfPlane_iff.mp (hsp.vertex_mem_openEdgeHalfPlane (i + s) (k + s)
        (fun h ↦ hki (add_right_cancel h))
        (by
          rw [finRotate_apply]
          exact fun h ↦ hkj (add_right_cancel (h.trans (add_right_comm i s 1)))))
  have hhull' : poly'.hull ℝ = poly.hull ℝ := by
    rw [Polygon.hull_def, Polygon.hull_def, Polygon.vertexSet_def, Polygon.vertexSet_def]
    congr 1; ext z; simp only [Set.mem_range, poly']
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + s, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k - s, by simpa [sub_add_cancel] using hk⟩⟩
  exact ⟨hsp', hhull'⟩

private lemma build_lifted_args_of_contacts {N : ℕ} [NeZero N] {ζ' : ℂ} {P' : Set ℂ}
    {poly' : Polygon ℂ N} {κ : ℕ} {β : Fin N → ℝ}
    (hext' : ExtremalPolygonSpec N ζ') (hmin' : IsMinBranchAreaPolygon N ζ' P')
    (hsp' : poly'.IsStrictlyPosConvex Complex.orientation) (hhull' : poly'.hull ℝ = P')
    (hκ1 : 1 ≤ κ) (hκN : κ < N) (hβ : ∀ i : Fin N, 0 ≤ β i ∧ β i < 1)
    (hcontacts : ∀ i : Fin N,
      ζ' * poly' (i - Fin.ofNat N κ) = β i • poly' (i - 1) + (1 - β i) • poly' i) :
    ∃ (θζ : ℝ) (Φ : ℤ → ℝ),
      (∀ i : Fin N, ζ' * poly' (i - Fin.ofNat N κ) ∈ halfOpenSide poly' i) ∧
      θζ ∈ Set.Ioo 0 (2 * Real.pi) ∧
      ζ' = (‖ζ'‖ : ℂ) * Complex.exp ((θζ : ℂ) * Complex.I) ∧
      StrictMono Φ ∧
      (∀ m : ℤ, Φ (m + (N : ℤ)) = Φ m + 2 * Real.pi) ∧
      (∀ m : ℤ, 0 < Φ m - Φ (m - 1) ∧ Φ m - Φ (m - 1) < Real.pi) ∧
      (∀ m : ℤ, poly' (finOfInt N m) =
        (‖poly' (finOfInt N m)‖ : ℂ) * Complex.exp ((Φ m : ℂ) * Complex.I)) ∧
      (∀ m : ℤ, Φ (m - 1) < Φ (m - (κ : ℤ)) + θζ ∧ Φ (m - (κ : ℤ)) + θζ ≤ Φ m) ∧
      (∀ m : ℤ, Φ (m - (κ : ℤ)) + θζ = Φ m ↔ β (finOfInt N m) = 0) ∧
      (((κ : ℝ) - 1) / (N : ℝ) < θζ / (2 * Real.pi) ∧
        θζ / (2 * Real.pi) < (κ : ℝ) / (N : ℝ)) := by
  have hN_pos : 0 < N := NeZero.pos N
  have h0P' : (0 : ℂ) ∈ interior P' := zero_mem_interior_of_isMinBranchAreaPolygon hext' hmin'
  obtain ⟨Φ, hΦ_mono, hΦ_per, hΦ_gap, hΦ_pol⟩ :=
    exists_lifted_arg_of_isStrictlyPosConvex hsp' (hhull'.symm ▸ h0P')
  let θζ : ℝ := if 0 < Complex.arg ζ' then Complex.arg ζ' else Complex.arg ζ' + 2 * Real.pi
  have harg_ne0 : Complex.arg ζ' ≠ 0 := fun h0 ↦ hext'.1 (by
    have := Complex.norm_mul_exp_arg_mul_I ζ'
    rw [h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at this; rw [← this]; simp)
  have hθζ_Ioo : θζ ∈ Set.Ioo 0 (2 * Real.pi) := by
    have hm := Complex.arg_mem_Ioc ζ'; dsimp [θζ]; split_ifs with hpos
    · exact ⟨hpos, by linarith [hm.2, Real.pi_pos]⟩
    · exact ⟨by linarith [hm.1], by linarith [lt_of_le_of_ne (not_lt.mp hpos) harg_ne0]⟩
  have hζ'_pol : ζ' = (‖ζ'‖ : ℂ) * Complex.exp ((θζ : ℂ) * Complex.I) := by
    dsimp [θζ]; split_ifs
    · exact (Complex.norm_mul_exp_arg_mul_I ζ').symm
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.exp_two_pi_mul_I, mul_one]
      exact (Complex.norm_mul_exp_arg_mul_I ζ').symm
  have hne_prev' : ∀ i : Fin N, poly' (i - 1) ≠ poly' i :=
    fun i h ↦ fin_sub_one_ne (by have := hsp'.three_le; omega) i (hsp'.injective h)
  have hhalf' : ∀ i : Fin N, ζ' * poly' (i - Fin.ofNat N κ) ∈ halfOpenSide poly' i := fun i ↦
    (mem_halfOpenSide_iff (hne_prev' i)).mpr ⟨β i, (hβ i).1, (hβ i).2, hcontacts i⟩
  have hpoly'_ne0 : ∀ i : Fin N, poly' i ≠ 0 := fun i ↦
    (areaForm_vertex_next_pos hsp' (hhull'.symm ▸ h0P') i).1
  have hlift_all : ∀ m : ℤ,
      (Φ (m - 1) < Φ (m - (κ : ℤ)) + θζ ∧ Φ (m - (κ : ℤ)) + θζ ≤ Φ m) ∧
      (Φ (m - (κ : ℤ)) + θζ = Φ m ↔ β (finOfInt N m) = 0) := by
    intro m; set i : Fin N := finOfInt N m; have hc := hcontacts i
    have hfin_k : finOfInt N (m - (κ : ℤ)) = i - Fin.ofNat N κ := by simp [i]
    have hfin_1 : finOfInt N (m - 1) = i - 1 := by simp [i]
    have hprod_pol : ζ' * poly' (i - Fin.ofNat N κ) =
        ((‖ζ'‖ * ‖poly' (i - Fin.ofNat N κ)‖ : ℝ) : ℂ) *
          Complex.exp (((Φ (m - (κ : ℤ)) + θζ : ℝ) : ℂ) * Complex.I) := by
      have hp := hΦ_pol (m - (κ : ℤ))
      rw [hfin_k] at hp
      conv_lhs =>
        rw [hζ'_pol, hp, mul_mul_mul_comm, mul_comm (Complex.exp ((θζ : ℂ) * Complex.I))]
      rw [Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
    have hbound_lo : 0 ≤ Φ (m - 1) - Φ (m - (κ : ℤ)) :=
      sub_nonneg.mpr (hΦ_mono.monotone (by omega : m - (κ : ℤ) ≤ m - 1))
    have hbound_hi : Φ m - Φ (m - (κ : ℤ)) < 2 * Real.pi := by
      have hlt : Φ m < Φ (m - (κ : ℤ) + (N : ℤ)) := hΦ_mono (by omega)
      rw [hΦ_per] at hlt; linarith
    rcases eq_or_lt_of_le (hβ i).1 with hβ0 | hβ_pos
    · have heq_v : ζ' * poly' (i - Fin.ofNat N κ) = poly' i := by
        rw [hc, ← hβ0, zero_smul, zero_add, sub_zero, one_smul]
      have hnorm_eq : ‖ζ'‖ * ‖poly' (i - Fin.ofNat N κ)‖ = ‖poly' i‖ := by rw [← norm_mul, heq_v]
      have hexp1 : Complex.exp (((Φ (m - (κ : ℤ)) + θζ - Φ m : ℝ) : ℂ) * Complex.I) = 1 := by
        have h_eq : ((‖poly' i‖ : ℝ) : ℂ) *
            Complex.exp (((Φ (m - (κ : ℤ)) + θζ : ℝ) : ℂ) * Complex.I) =
            ((‖poly' i‖ : ℝ) : ℂ) * Complex.exp ((Φ m : ℂ) * Complex.I) := by
          conv_lhs => rw [← hnorm_eq]
          rw [← hprod_pol, heq_v]
          simpa [i] using hΦ_pol m
        have h1 := mul_left_cancel₀
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hpoly'_ne0 i))) h_eq
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hexp1
      have hqR : Φ (m - (κ : ℤ)) + θζ - Φ m = (q : ℝ) * (2 * Real.pi) := by
        have := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hq
        simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re] at this
        simpa [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using this
      have hq0 : q = 0 := by
        have hpi := Real.pi_pos
        have h1 : (-1 : ℤ) < q := by
          exact_mod_cast (by nlinarith [hθζ_Ioo.1, hbound_hi] : (-1 : ℝ) < (q : ℝ))
        have h2 : q < (1 : ℤ) := by
          exact_mod_cast (by
            nlinarith [hθζ_Ioo.2, hΦ_mono (by omega : m - (κ : ℤ) < m)] : (q : ℝ) < 1)
        omega
      have heq_ang : Φ (m - (κ : ℤ)) + θζ = Φ m := by
        rw [hq0, Int.cast_zero, zero_mul] at hqR; linarith
      exact ⟨⟨by linarith [(hΦ_gap m).1], heq_ang.le⟩, ⟨fun _ ↦ hβ0.symm, fun _ ↦ heq_ang⟩⟩
    · have ha_pos := (areaForm_vertex_next_pos hsp' (hhull'.symm ▸ h0P') (i - 1)).2
      rw [sub_add_cancel] at ha_pos
      have ha1 : 0 < Complex.orientation.areaForm (poly' (i - 1))
          (ζ' * poly' (i - Fin.ofNat N κ)) := by
        rw [hc, map_add, map_smul, map_smul, Complex.orientation.areaForm_apply_self, smul_zero,
          zero_add, smul_eq_mul]
        exact mul_pos (sub_pos.mpr (hβ i).2) ha_pos
      have ha2 : 0 < Complex.orientation.areaForm (ζ' * poly' (i - Fin.ofNat N κ)) (poly' i) := by
        rw [hc, LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂,
          Complex.orientation.areaForm_apply_self, smul_zero, add_zero, smul_eq_mul]
        exact mul_pos hβ_pos ha_pos
      have h1_pol := hΦ_pol (m - 1); rw [hfin_1] at h1_pol
      have hm_pol := hΦ_pol m; change poly' i = _ at hm_pol
      obtain ⟨q, hq1, hq2⟩ := (polar_openSector_iff (norm_pos_iff.mpr (hpoly'_ne0 (i - 1)))
        (norm_pos_iff.mpr (hpoly'_ne0 i))
        (mul_pos hext'.2.1 (norm_pos_iff.mpr (hpoly'_ne0 (i - Fin.ofNat N κ))))
        (hΦ_gap m).1 (hΦ_gap m).2).mp
        ⟨by rw [← h1_pol, ← hprod_pol]; exact ha1,
         by rw [← hprod_pol, ← hm_pol]; exact ha2⟩
      have hq0 : q = 0 := by
        have hpi := Real.pi_pos
        have h1 : q < (1 : ℤ) := by
          exact_mod_cast (by nlinarith [hq1, hbound_lo, hθζ_Ioo.2] : (q : ℝ) < 1)
        have h2 : (-1 : ℤ) < q := by
          exact_mod_cast (by nlinarith [hq2, hbound_hi, hθζ_Ioo.1] : (-1 : ℝ) < (q : ℝ))
        omega
      rw [hq0, Int.cast_zero, mul_zero, add_zero] at hq1 hq2
      exact ⟨⟨hq1, hq2.le⟩, ⟨fun h ↦ (hq2.ne h).elim, fun h ↦ (hβ_pos.ne' h).elim⟩⟩
  have hsum_shift : ∀ d : ℕ, ∑ m ∈ Finset.range N, (Φ (m : ℤ) - Φ ((m : ℤ) - (d : ℤ))) =
      (d : ℝ) * (2 * Real.pi) := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      have hsplit : ∀ m : ℕ, Φ (m : ℤ) - Φ ((m : ℤ) - ((d + 1 : ℕ) : ℤ)) =
          (Φ (m : ℤ) - Φ ((m : ℤ) - (d : ℤ))) +
          (Φ ((m : ℤ) - (d : ℤ)) - Φ ((m : ℤ) - (d : ℤ) - 1)) := fun m ↦ by push_cast; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ih]
      have htele : ∀ n : ℕ, ∑ m ∈ Finset.range n,
          (Φ ((m : ℤ) - (d : ℤ)) - Φ ((m : ℤ) - (d : ℤ) - 1)) =
          Φ ((n : ℤ) - (d : ℤ) - 1) - Φ (-(d : ℤ) - 1) := by
        intro n; induction n with
        | zero => simp
        | succ n ihn => rw [Finset.sum_range_succ, ihn]; push_cast; ring
      rw [htele N, show (N : ℤ) - (d : ℤ) - 1 = (-(d : ℤ) - 1) + (N : ℤ) by ring, hΦ_per]
      push_cast; ring
  have hsh1 := hsum_shift 1; simp only [Nat.cast_one] at hsh1
  have hsum_lo : ((κ : ℝ) - 1) * (2 * Real.pi) < (N : ℝ) * θζ := by
    have h1 : ∑ m ∈ Finset.range N, (Φ ((m : ℤ) - 1) - Φ ((m : ℤ) - (κ : ℤ))) <
        ∑ _ ∈ Finset.range N, θζ :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN_pos.ne') fun m _ ↦ by
        linarith [(hlift_all (m : ℤ)).1.1]
    have h2 : ∑ m ∈ Finset.range N, (Φ ((m : ℤ) - 1) - Φ ((m : ℤ) - (κ : ℤ))) =
        ∑ m ∈ Finset.range N, (Φ (m : ℤ) - Φ ((m : ℤ) - (κ : ℤ))) -
        ∑ m ∈ Finset.range N, (Φ (m : ℤ) - Φ ((m : ℤ) - 1)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h2, hsum_shift κ, hsh1, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    linarith
  have hsum_hi : (N : ℝ) * θζ < (κ : ℝ) * (2 * Real.pi) := by
    have hle : (N : ℝ) * θζ ≤ (κ : ℝ) * (2 * Real.pi) := by
      have h1 : ∑ _ ∈ Finset.range N, θζ ≤
          ∑ m ∈ Finset.range N, (Φ (m : ℤ) - Φ ((m : ℤ) - (κ : ℤ))) :=
        Finset.sum_le_sum fun m _ ↦ by linarith [(hlift_all (m : ℤ)).1.2]
      rw [hsum_shift κ, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1; exact h1
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hall_eq : ∀ m ∈ Finset.range N, θζ = Φ (m : ℤ) - Φ ((m : ℤ) - (κ : ℤ)) := by
      have hdiff0 : ∑ m ∈ Finset.range N, (Φ (m : ℤ) - Φ ((m : ℤ) - (κ : ℤ)) - θζ) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_shift κ, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, heq, sub_self]
      intro m hm
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
        linarith [(hlift_all (k : ℤ)).1.2]).mp hdiff0 m hm
      linarith
    have hβ_all0 : ∀ i : Fin N, β i = 0 := fun i ↦ by
      have := hall_eq i.val (Finset.mem_range.mpr i.isLt)
      exact ((hlift_all (i.val : ℤ)).2).mp (by linarith) |> (by simpa using ·)
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
      (fun i ↦ ‖poly' i‖) ⟨0, Finset.mem_univ 0⟩
    have hc0 := hcontacts i₀
    rw [hβ_all0 i₀, zero_smul, zero_add, sub_zero, one_smul] at hc0
    have hnorm : ‖poly' i₀‖ = ‖ζ'‖ * ‖poly' (i₀ - Fin.ofNat N κ)‖ := by rw [← hc0, norm_mul]
    have hpos0 : 0 < ‖poly' i₀‖ := norm_pos_iff.mpr (hpoly'_ne0 i₀)
    have hle_max := hi₀ (i₀ - Fin.ofNat N κ) (Finset.mem_univ _)
    nlinarith [hext'.2.1, hext'.2.2.1, norm_nonneg (poly' (i₀ - Fin.ofNat N κ)), hnorm, hpos0,
      hle_max]
  refine ⟨θζ, Φ, hhalf', hθζ_Ioo, hζ'_pol, hΦ_mono, hΦ_per, hΦ_gap, hΦ_pol,
    fun m ↦ (hlift_all m).1, fun m ↦ (hlift_all m).2, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

/-- **Cyclic normal contact polygon** (`eq:contacts`, `eq:lift`): under `ExtremalPolygonSpec N ζ`,
after possibly conjugating `(ζ, P) ↦ (conj ζ, conj P)` and reflecting when `κ = N`, there exists a
branch-and-area-minimizing strictly positively convex polygon `poly` with shift `1 ≤ κ < N`,
half-open contact coefficients `β i ∈ [0, 1)`, and lifted real arguments `Φ`, `θζ`. -/
theorem exists_cyclic_normal_contact_polygon {N : ℕ} [NeZero N] {ζ : ℂ}
    (hext : ExtremalPolygonSpec N ζ) :
    ∃ (ζ' : ℂ) (P' : Set ℂ) (poly : Polygon ℂ N) (κ : ℕ) (β : Fin N → ℝ)
      (θζ : ℝ) (Φ : ℤ → ℝ),
      (ζ' = ζ ∨ ζ' = conj ζ) ∧
      ExtremalPolygonSpec N ζ' ∧
      IsMinBranchAreaPolygon N ζ' P' ∧
      poly.IsStrictlyPosConvex Complex.orientation ∧
      poly.hull ℝ = P' ∧
      1 ≤ κ ∧ κ < N ∧
      (∀ i : Fin N, 0 ≤ β i ∧ β i < 1) ∧
      (∀ i : Fin N, ζ' * poly (i - Fin.ofNat N κ) = β i • poly (i - 1) + (1 - β i) • poly i) ∧
      (∀ i : Fin N, ζ' * poly (i - Fin.ofNat N κ) ∈ halfOpenSide poly i) ∧
      θζ ∈ Set.Ioo 0 (2 * Real.pi) ∧
      ζ' = (‖ζ'‖ : ℂ) * Complex.exp ((θζ : ℂ) * Complex.I) ∧
      StrictMono Φ ∧
      (∀ m : ℤ, Φ (m + (N : ℤ)) = Φ m + 2 * Real.pi) ∧
      (∀ m : ℤ, 0 < Φ m - Φ (m - 1) ∧ Φ m - Φ (m - 1) < Real.pi) ∧
      (∀ m : ℤ, poly (finOfInt N m) =
        (‖poly (finOfInt N m)‖ : ℂ) * Complex.exp ((Φ m : ℂ) * Complex.I)) ∧
      (∀ m : ℤ, Φ (m - 1) < Φ (m - (κ : ℤ)) + θζ ∧ Φ (m - (κ : ℤ)) + θζ ≤ Φ m) ∧
      (∀ m : ℤ, Φ (m - (κ : ℤ)) + θζ = Φ m ↔ β (finOfInt N m) = 0) ∧
      (((κ : ℝ) - 1) / (N : ℝ) < θζ / (2 * Real.pi) ∧
        θζ / (2 * Real.pi) < (κ : ℝ) / (N : ℝ)) := by
  have hn3 : 3 ≤ N := extremalPolygonSpec_three_le hext
  obtain ⟨ζ₁, P₁, poly₁, s, β₁, hζ₁, hext₁, hmin₁, hsp₁, hhull₁, hβ₁, hc₁⟩ :=
    exists_halfOpen_side_assignment hext
  by_cases hs0 : s.val = 0
  · have hs_eq0 : s = 0 := Fin.ext hs0
    have h0P₁ := zero_mem_interior_of_isMinBranchAreaPolygon hext₁ hmin₁
    have hβ₁_pos : ∀ i : Fin N, 0 < β₁ i := fun i ↦ by
      refine lt_of_le_of_ne (hβ₁ i).1 fun h0 ↦ ?_
      have hci := hc₁ i; rw [hs_eq0, sub_zero, ← h0, zero_smul, zero_add, sub_zero, one_smul] at hci
      have hne0 := (areaForm_vertex_next_pos hsp₁ (hhull₁.symm ▸ h0P₁) i).1
      have hnorm := congrArg norm hci; rw [norm_mul] at hnorm
      nlinarith [hext₁.2.2.1, norm_pos_iff.mpr hne0]
    let poly₂ : Polygon ℂ N := (poly₁.map Complex.conjCLE.toAffineMap).reverse
    have hsp₂ : poly₂.IsStrictlyPosConvex Complex.orientation :=
      isStrictlyPosConvex_conj_reverse hsp₁
    have hhull₂ : poly₂.hull ℝ = Complex.conjCLE '' P₁ := by
      rw [Polygon.hull_reverse, Polygon.hull_map, hhull₁]; rfl
    let β₂ : Fin N → ℝ := fun k ↦ 1 - β₁ (1 - k)
    have hβ₂ : ∀ k : Fin N, 0 ≤ β₂ k ∧ β₂ k < 1 := fun k ↦
      ⟨sub_nonneg.mpr (hβ₁ (1 - k)).2.le, by linarith [hβ₁_pos (1 - k)]⟩
    have hc₂ : ∀ k : Fin N,
        conj ζ₁ * poly₂ (k - Fin.ofNat N 1) = β₂ k • poly₂ (k - 1) + (1 - β₂ k) • poly₂ k := by
      intro k
      have h1 := congrArg conj (hc₁ (1 - k))
      rw [hs_eq0, sub_zero, map_mul, map_add, Complex.real_smul, Complex.real_smul, map_mul,
        map_mul, Complex.conj_ofReal, Complex.conj_ofReal] at h1
      have hp : ∀ j : Fin N, poly₂ j = conj (poly₁ (-j)) := fun j ↦ by
        simp only [poly₂, Polygon.reverse_apply, Polygon.map_apply]; rfl
      have hfin1 : Fin.ofNat N 1 = (1 : Fin N) := by ext; simp
      simp_rw [hfin1, hp]
      rw [show -(k - 1) = 1 - k by abel, show -k = 1 - k - 1 by abel, h1]
      simp only [β₂, Complex.real_smul]; push_cast; ring
    have hζ₂ : conj ζ₁ = ζ ∨ conj ζ₁ = conj ζ :=
      hζ₁.elim (fun h ↦ Or.inr (h ▸ rfl)) (fun h ↦ Or.inl (by rw [h, Complex.conj_conj]))
    obtain ⟨θζ, Φ, hrest⟩ := build_lifted_args_of_contacts (extremalPolygonSpec_conj hext₁)
      (isMinBranchAreaPolygon_conj hmin₁) hsp₂ hhull₂ le_rfl (by omega) hβ₂ hc₂
    exact ⟨conj ζ₁, Complex.conjCLE '' P₁, poly₂, 1, β₂, θζ, Φ, hζ₂,
      extremalPolygonSpec_conj hext₁, isMinBranchAreaPolygon_conj hmin₁, hsp₂, hhull₂,
      le_rfl, by omega, hβ₂, hc₂, hrest⟩
  · have hs_eq : Fin.ofNat N s.val = s := by ext; simp
    rw [← hs_eq] at hc₁
    obtain ⟨θζ, Φ, hrest⟩ := build_lifted_args_of_contacts hext₁ hmin₁ hsp₁ hhull₁
      (by omega) s.isLt hβ₁ hc₁
    exact ⟨ζ₁, P₁, poly₁, s.val, β₁, θζ, Φ, hζ₁, hext₁, hmin₁, hsp₁, hhull₁,
      by omega, s.isLt, hβ₁, hc₁, hrest⟩

/-! ### Section 2: Interval Normal Form (`prop:interval`, `eq:record`) -/

/-- **Interval normal form and record time** (`prop:interval`, `eq:record`): after a cyclic
relabelling of the vertices of a minimal-branch minimal-area invariant polygon, the positive
contact weights `I = {i | 0 < β i}` form a single initial interval `{1, ..., φ}` (or all of
`Fin N` if `φ = N`), with `Nat.gcd N κ ≤ φ`, and `φ` is a record deficit. -/
theorem branch_interval_normal_form {N : ℕ} [NeZero N] {ζ : ℂ}
    (hext : ExtremalPolygonSpec N ζ) :
    ∃ (ζ' : ℂ) (P' : Set ℂ) (poly : Polygon ℂ N) (κ : ℕ) (β : Fin N → ℝ)
      (θζ : ℝ) (Φ : ℤ → ℝ) (φ h : ℕ),
      (ζ' = ζ ∨ ζ' = conj ζ) ∧
      ExtremalPolygonSpec N ζ' ∧
      IsMinBranchAreaPolygon N ζ' P' ∧
      poly.IsStrictlyPosConvex Complex.orientation ∧
      poly.hull ℝ = P' ∧
      1 ≤ κ ∧ κ < N ∧
      φ = vertexBranchCount (Algebra.lmul ℝ ℂ ζ') P' ∧
      Nat.gcd N κ ≤ φ ∧ 1 ≤ φ ∧ φ ≤ N ∧
      (∀ i : Fin N, 0 ≤ β i ∧ β i < 1) ∧
      (∀ i : Fin N, ζ' * poly (i - Fin.ofNat N κ) = β i • poly (i - 1) + (1 - β i) • poly i) ∧
      (∀ i : Fin N, ζ' * poly (i - Fin.ofNat N κ) ∈ halfOpenSide poly i) ∧
      θζ ∈ Set.Ioo 0 (2 * Real.pi) ∧
      ζ' = (‖ζ'‖ : ℂ) * Complex.exp ((θζ : ℂ) * Complex.I) ∧
      StrictMono Φ ∧
      (∀ m : ℤ, Φ (m + (N : ℤ)) = Φ m + 2 * Real.pi) ∧
      (∀ m : ℤ, 0 < Φ m - Φ (m - 1) ∧ Φ m - Φ (m - 1) < Real.pi) ∧
      (∀ m : ℤ, poly (finOfInt N m) =
        (‖poly (finOfInt N m)‖ : ℂ) * Complex.exp ((Φ m : ℂ) * Complex.I)) ∧
      (∀ m : ℤ, Φ (m - 1) < Φ (m - (κ : ℤ)) + θζ ∧ Φ (m - (κ : ℤ)) + θζ ≤ Φ m) ∧
      (∀ m : ℤ, Φ (m - (κ : ℤ)) + θζ = Φ m ↔ β (finOfInt N m) = 0) ∧
      (((κ : ℝ) - 1) / (N : ℝ) < θζ / (2 * Real.pi) ∧
        θζ / (2 * Real.pi) < (κ : ℝ) / (N : ℝ)) ∧
      (φ < N → ∀ i : Fin N, 0 < β i ↔ 1 ≤ i.val ∧ i.val ≤ φ) ∧
      (φ = N → ∀ i : Fin N, 0 < β i) ∧
      (φ < N → 0 < h ∧ IsRecordTime N κ h ∧ recordDeficit N κ h = φ) ∧
      (φ = N → h = 0 ∧ IsRecordTime N κ h ∧ recordDeficit N κ h = φ) := by
  classical
  have hn3 : 3 ≤ N := extremalPolygonSpec_three_le hext
  have hN_pos : 0 < N := NeZero.pos N
  obtain ⟨ζ', P', poly₀, κ, β₀, θζ, Φ₀, hζ', hext', hmin', hsp₀, hhull₀, hκ1, hκN, hβ₀,
    hc₀, hhalf₀, hθζ_Ioo, hζ'_pol, hΦ₀_mono, hΦ₀_per, hΦ₀_gap, hΦ₀_pol, hΦ₀_bd, hΦ₀_eq,
    hθζ_bd⟩ := exists_cyclic_normal_contact_polygon hext
  have h0P' := zero_mem_interior_of_isMinBranchAreaPolygon hext' hmin'
  let T : ℂ →ₗ[ℝ] ℂ := Algebra.lmul ℝ ℂ ζ'
  set φ : ℕ := vertexBranchCount T P'
  let I₀ : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ 0 < β₀ k
  have hφ_eq : φ = I₀.card := by
    simpa [φ, T, hhull₀, I₀] using vertexBranchCount_eq_card_pos_beta hsp₀ hβ₀ hc₀
  -- Step 1: `Nat.gcd N κ ≤ φ`
  set δ : ℕ := Nat.gcd N κ
  have hδ_pos : 0 < δ := Nat.gcd_pos_of_pos_left κ hN_pos
  have hδ_le_N : δ ≤ N := Nat.le_of_dvd hN_pos (Nat.gcd_dvd_left N κ)
  have hδ_le_φ : δ ≤ φ := by
    have hmeet : ∀ r : Fin δ, ∃ k ∈ I₀, k.val % δ = r.val := by
      intro r; by_contra hno; push Not at hno
      let k₀ : Fin N := ⟨r.val, lt_of_lt_of_le r.isLt hδ_le_N⟩
      have hmod_inv : ∀ t : ℕ, (k₀ + Fin.ofNat N (t * κ)).val % δ = r.val := fun t ↦ by
        rw [Fin.val_add, Fin.val_ofNat, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left N κ),
          Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left N κ),
          Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (Nat.gcd_dvd_right N κ) t),
          add_zero, Nat.mod_mod, Nat.mod_eq_of_lt r.isLt]
      have hβ_zero : ∀ t : ℕ, β₀ (k₀ + Fin.ofNat N (t * κ)) = 0 := fun t ↦ by
        have hnot := hno (k₀ + Fin.ofNat N (t * κ))
        simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact le_antisymm (not_lt.mp (fun hlt ↦ hnot hlt (hmod_inv t))) (hβ₀ _).1
      have hpow : ∀ t : ℕ, ζ' ^ t * poly₀ k₀ = poly₀ (k₀ + Fin.ofNat N (t * κ)) := fun t ↦ by
        induction t with
        | zero => simp
        | succ t ih =>
          have hc := hc₀ (k₀ + Fin.ofNat N ((t + 1) * κ))
          rw [hβ_zero (t + 1), zero_smul, zero_add, sub_zero, one_smul] at hc
          have hsub : k₀ + Fin.ofNat N ((t + 1) * κ) - Fin.ofNat N κ =
              k₀ + Fin.ofNat N (t * κ) := by
            rw [Nat.succ_mul, ← finOfInt_natCast, Nat.cast_add, finOfInt_add, finOfInt_natCast,
              finOfInt_natCast]; abel
          rw [hsub] at hc
          rw [pow_succ', mul_assoc, ih, hc]
      set L : ℕ := N / δ
      have hL_pos : 0 < L := Nat.div_pos hδ_le_N hδ_pos
      have hL_mul : (L * κ) % N = 0 := by
        have hdiv : L * δ = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N κ)
        obtain ⟨K, hK⟩ := Nat.gcd_dvd_right N κ
        rw [hK, show L * (δ * K) = (L * δ) * K by ring, hdiv, Nat.mul_mod_right]
      have hL_fin : Fin.ofNat N (L * κ) = 0 := by ext; simp [hL_mul]
      have hfix := hpow L; rw [hL_fin, add_zero] at hfix
      have hnorm : ‖ζ'‖ ^ L * ‖poly₀ k₀‖ = ‖poly₀ k₀‖ := by
        simpa [norm_mul, norm_pow] using congrArg norm hfix
      have hpk_pos : 0 < ‖poly₀ k₀‖ :=
        norm_pos_iff.mpr (areaForm_vertex_next_pos hsp₀ (hhull₀.symm ▸ h0P') k₀).1
      have hpow_lt : ‖ζ'‖ ^ L < 1 := pow_lt_one₀ hext'.2.1.le hext'.2.2.1 hL_pos.ne'
      nlinarith
    have hsurj : Function.Surjective
        (fun k : I₀ ↦ (⟨k.1.val % δ, Nat.mod_lt _ hδ_pos⟩ : Fin δ)) := fun r ↦ by
      obtain ⟨k, hkI, hkr⟩ := hmeet r; exact ⟨⟨k, hkI⟩, Fin.ext hkr⟩
    simpa [hφ_eq] using Fintype.card_le_of_surjective _ hsurj
  have hφ1 : 1 ≤ φ := le_trans hδ_pos hδ_le_φ
  have hφN : φ ≤ N := by rw [hφ_eq]; simpa using I₀.card_le_univ
  -- Step 2: Rotate `poly₀` to put active indices in `{1, ..., φ}` when `φ < N`
  have hshift_exists : ∃ s : Fin N,
      (φ < N → ∀ i : Fin N, 0 < β₀ (i + s) ↔ 1 ≤ i.val ∧ i.val ≤ φ) ∧
      (φ = N → ∀ i : Fin N, 0 < β₀ (i + s)) := by
    by_cases hφ_lt : φ < N
    · let J : Finset (Fin N) := I₀.filter fun i : Fin N ↦ i + 1 ∉ I₀
      have hI₀_ne_univ : I₀ ≠ Finset.univ := fun heq ↦ by
        rw [hφ_eq, heq, Finset.card_univ, Fintype.card_fin] at hφ_lt; omega
      have hJ_ne : J.Nonempty := by
        by_contra hJ_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hJ_empty
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < I₀.card)
        have hall_I : ∀ t : ℕ, a₀ + Fin.ofNat N t ∈ I₀ := fun t ↦ by
          induction t with
          | zero => simpa using ha₀
          | succ t ih =>
            by_contra hnot
            rw [fin_ofNat_succ, ← add_assoc] at hnot
            have hmem : a₀ + Fin.ofNat N t ∈ J := Finset.mem_filter.mpr ⟨ih, hnot⟩
            rw [hJ_empty] at hmem
            exact Finset.notMem_empty _ hmem
        apply hI₀_ne_univ; ext x; simp only [Finset.mem_univ, iff_true]
        have hx : x = a₀ + Fin.ofNat N (x - a₀).val := by simp
        rw [hx]; exact hall_I _
      obtain ⟨vstar, hvstar_ext, hvstar_norm⟩ := hmin'.1.2.2.2.2.2
      obtain ⟨istar, histar⟩ := Polygon.mem_vertexSet_iff.mp
        (hsp₀.extremePoints_hull ▸ hhull₀ ▸ hvstar_ext)
      have hJ_uniq : ∀ i ∈ J, i = istar := fun i hi ↦ by
        have hiI : i ∈ I₀ := (Finset.mem_filter.mp hi).1
        have hi1I : i + 1 ∉ I₀ := (Finset.mem_filter.mp hi).2
        have hβi : 0 < β₀ i := (Finset.mem_filter.mp hiI).2
        have hβi1 : β₀ (i + 1) = 0 := by
          simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hi1I
          exact le_antisymm (not_lt.mp hi1I) (hβ₀ (i + 1)).1
        obtain ⟨hsp', hsub_hull, hTP_sub, _, hcard', -, hcontacts', -⟩ :=
          interchange_lemma hext' hκ1 hκN hsp₀ hβ₀ hc₀ i hβi hβi1
        let poly' : Polygon ℂ N :=
          ⟨fun k ↦ if k = i then ζ' * poly₀ (i - Fin.ofNat N κ) else poly₀ k⟩
        change poly'.IsStrictlyPosConvex Complex.orientation at hsp'
        change poly'.hull ℝ ⊆ poly₀.hull ℝ at hsub_hull
        change (ζ' • poly₀.hull ℝ) ⊆ poly'.hull ℝ at hTP_sub
        change ((poly'.hull ℝ).extremePoints ℝ).ncard = N at hcard'
        by_contra hne_star
        have hpoly'_star : poly' istar = vstar := by simp [poly', Ne.symm hne_star, histar]
        have hQ_vert : (poly'.hull ℝ).extremePoints ℝ ⊆
            P'.extremePoints ℝ ∪ (ζ' • P'.extremePoints ℝ) := by
          rw [hsp'.extremePoints_hull, Polygon.vertexSet_def]
          rintro _ ⟨k, rfl⟩; dsimp [poly']; split_ifs
          · exact Or.inr ⟨poly₀ (i - Fin.ofNat N κ),
              hhull₀ ▸ hsp₀.extremePoints_hull ▸ poly₀.apply_mem_vertexSet _, rfl⟩
          · exact Or.inl (hhull₀ ▸ hsp₀.extremePoints_hull ▸ poly₀.apply_mem_vertexSet k)
        have hQ_eq := eq_of_subcut_isMinBranchAreaPolygon (norm_pos_iff.mp hext'.2.1) hmin'
          (isPolytope_hull_of_isStrictlyPosConvex hsp').1 (hhull₀ ▸ hTP_sub) (hhull₀ ▸ hsub_hull)
          hcard' hQ_vert
          ⟨vstar, hvstar_ext, hvstar_norm, hpoly'_star ▸ poly'.apply_mem_hull ℝ istar⟩
        have hpi_ext : poly₀ i ∈ (poly'.hull ℝ).extremePoints ℝ := by
          rw [hQ_eq, ← hhull₀, hsp₀.extremePoints_hull]; exact poly₀.apply_mem_vertexSet i
        rw [hsp'.extremePoints_hull, Polygon.vertexSet_def] at hpi_ext
        obtain ⟨k, hk⟩ := hpi_ext
        by_cases hki : k = i
        · rw [hki] at hk; simp only [poly', ↓reduceIte] at hk
          have hc := hc₀ i; rw [hk] at hc
          have hzero : β₀ i • (poly₀ (i - 1) - poly₀ i) = 0 := by
            rw [sub_smul, one_smul] at hc
            rw [smul_sub]
            calc β₀ i • poly₀ (i - 1) - β₀ i • poly₀ i
                = (β₀ i • poly₀ (i - 1) + (poly₀ i - β₀ i • poly₀ i)) - poly₀ i := by abel
              _ = poly₀ i - poly₀ i := by rw [← hc]
              _ = 0 := sub_self _
          have hne_prev : poly₀ (i - 1) ≠ poly₀ i :=
            fun h ↦ fin_sub_one_ne (by omega) i (hsp₀.injective h)
          exact hne_prev (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hβi.ne'))
        · simp only [poly', hki, ↓reduceIte] at hk
          exact hki (hsp₀.injective hk)
      have histar_J : istar ∈ J := by
        obtain ⟨j, hj⟩ := hJ_ne; rwa [← hJ_uniq j hj]
      have histar_I : istar ∈ I₀ := (Finset.mem_filter.mp histar_J).1
      have histar1_I : istar + 1 ∉ I₀ := (Finset.mem_filter.mp histar_J).2
      let g : ℕ → Fin N := fun t ↦ (istar + 1) + Fin.ofNat N t
      have hg_inj : ∀ a b : ℕ, a < N → b < N → g a = g b → a = b := fun a b ha hb h ↦ by
        have hv := congrArg Fin.val (add_left_cancel h)
        rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
      have hN1_g : g (N - 1) = istar := by
        apply Fin.ext
        simp only [g, Fin.val_add, Fin.val_one' (n := N), Fin.val_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc,
          Nat.add_sub_of_le hN_pos, Nat.add_mod_right, Nat.mod_eq_of_lt istar.isLt]
      have hex_g : ∃ t : ℕ, t < N ∧ g t ∈ I₀ := ⟨N - 1, by omega, hN1_g ▸ histar_I⟩
      let t₀ : ℕ := Nat.find hex_g
      have ht₀_spec : t₀ < N ∧ g t₀ ∈ I₀ := Nat.find_spec hex_g
      have ht₀_pos : 0 < t₀ := Nat.pos_of_ne_zero fun h0 ↦ by
        have := ht₀_spec.2; rw [h0] at this; exact histar1_I (by simpa [g] using this)
      have hg_mem_iff : ∀ t : ℕ, t < N → (g t ∈ I₀ ↔ t₀ ≤ t) := fun t htN ↦ by
        refine ⟨fun hgt ↦ not_lt.mp fun hlt ↦ Nat.find_min hex_g hlt ⟨htN, hgt⟩, fun hle ↦ ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        induction d with
        | zero => exact ht₀_spec.2
        | succ d ih =>
          have ih' := ih (by omega) (Nat.le_add_right t₀ d)
          by_contra hnot
          have hg_next : g (t₀ + d) + 1 = g (t₀ + (d + 1)) := by
            apply Fin.ext
            simp [g, Fin.val_add, Nat.add_assoc]
          have hJ_mem : g (t₀ + d) ∈ J := Finset.mem_filter.mpr ⟨ih', hg_next.symm ▸ hnot⟩
          have heq := hg_inj (t₀ + d) (N - 1) (by omega) (by omega)
            ((hJ_uniq _ hJ_mem).trans hN1_g.symm)
          omega
      have ht₀_eq : t₀ = N - φ := by
        have hbij : I₀ = Finset.image g (Finset.Ico t₀ N) := by
          ext x; constructor
          · intro hx
            have hg_val : g (x - (istar + 1)).val = x := by simp [g]
            refine Finset.mem_image.mpr
              ⟨(x - (istar + 1)).val, Finset.mem_Ico.mpr ⟨?_, Fin.isLt _⟩, hg_val⟩
            exact (hg_mem_iff _ (Fin.isLt _)).mp (hg_val.symm ▸ hx)
          · intro hx
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
            exact (hg_mem_iff t (Finset.mem_Ico.mp ht).2).mpr (Finset.mem_Ico.mp ht).1
        have hcard_eq : I₀.card = N - t₀ := by
          rw [hbij, Finset.card_image_of_injOn fun a ha b hb h ↦
            hg_inj a b (Finset.mem_Ico.mp ha).2 (Finset.mem_Ico.mp hb).2 h, Nat.card_Ico]
        omega
      let s : Fin N := istar - Fin.ofNat N φ
      refine ⟨s, fun _ i ↦ ?_, fun h ↦ by omega⟩
      have hi_mem : i + s ∈ I₀ ↔ 1 ≤ i.val ∧ i.val ≤ φ := by
        by_cases h1 : 1 ≤ i.val ∧ i.val ≤ φ
        · have ht_eq : i + s = g (N - φ + (i.val - 1)) := by
            have hisub := fin_one_add_ofNat_eq_sub (N - φ + (i.val - 1)) φ i (by
              rw [show 1 + (N - φ + (i.val - 1)) + φ = i.val + 1 * N by omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt])
            calc i + s = istar + (i - Fin.ofNat N φ) := by dsimp [s]; abel
              _ = istar + ((1 : Fin N) + Fin.ofNat N (N - φ + (i.val - 1))) := by rw [hisub]
              _ = g (N - φ + (i.val - 1)) := by dsimp [g]; abel
          rw [ht_eq, hg_mem_iff _ (by omega), ht₀_eq]; exact iff_of_true (by omega) h1
        · rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
          · have hi_eq0 : i = 0 := Fin.ext hi0
            have ht_eq : i + s = g (N - φ - 1) := by
              have hisub := fin_one_add_ofNat_eq_sub (N - φ - 1) φ 0 (by
                rw [show 1 + (N - φ - 1) + φ = N by omega, Nat.mod_self, Fin.val_zero])
              calc i + s = istar + (0 - Fin.ofNat N φ) := by dsimp [s]; rw [hi_eq0]; abel
                _ = istar + ((1 : Fin N) + Fin.ofNat N (N - φ - 1)) := by rw [hisub]
                _ = g (N - φ - 1) := by dsimp [g]; abel
            rw [ht_eq, hg_mem_iff _ (by omega), ht₀_eq]; exact iff_of_false (by omega) h1
          · have hiphi : φ < i.val := by omega
            have ht_eq : i + s = g (i.val - φ - 1) := by
              have hisub := fin_one_add_ofNat_eq_sub (i.val - φ - 1) φ i (by
                rw [show 1 + (i.val - φ - 1) + φ = i.val by omega, Nat.mod_eq_of_lt i.isLt])
              calc i + s = istar + (i - Fin.ofNat N φ) := by dsimp [s]; abel
                _ = istar + ((1 : Fin N) + Fin.ofNat N (i.val - φ - 1)) := by rw [hisub]
                _ = g (i.val - φ - 1) := by dsimp [g]; abel
            rw [ht_eq, hg_mem_iff _ (by omega), ht₀_eq]; exact iff_of_false (by omega) h1
      simpa [I₀] using hi_mem
    · have hφN_eq : φ = N := by omega
      have hI₀_univ : I₀ = Finset.univ := Finset.eq_univ_of_card I₀ (by rw [← hφ_eq, hφN_eq,
        Fintype.card_fin])
      refine ⟨0, fun h ↦ by omega, fun _ i ↦ ?_⟩
      have hi_mem : i ∈ I₀ := hI₀_univ.symm ▸ Finset.mem_univ i
      simpa using (Finset.mem_filter.mp hi_mem).2
  obtain ⟨s, hs_lt, hs_eq⟩ := hshift_exists
  let poly : Polygon ℂ N := ⟨fun k ↦ poly₀ (k + s)⟩
  let β : Fin N → ℝ := fun k ↦ β₀ (k + s)
  let Φ : ℤ → ℝ := fun m ↦ Φ₀ (m + (s.val : ℤ))
  have ⟨hsp, hhull⟩ := isStrictlyPosConvex_shift hsp₀ s
  have hβ : ∀ i : Fin N, 0 ≤ β i ∧ β i < 1 := fun i ↦ hβ₀ (i + s)
  have hc : ∀ i : Fin N,
      ζ' * poly (i - Fin.ofNat N κ) = β i • poly (i - 1) + (1 - β i) • poly i := fun i ↦ by
    have h1 := hc₀ (i + s)
    rwa [show i + s - Fin.ofNat N κ = i - Fin.ofNat N κ + s by abel,
      show i + s - 1 = i - 1 + s by abel] at h1
  have hhalf : ∀ i : Fin N, ζ' * poly (i - Fin.ofNat N κ) ∈ halfOpenSide poly i := fun i ↦
    (mem_halfOpenSide_iff fun h ↦ fin_sub_one_ne (by omega) i (hsp.injective h)).mpr
      ⟨β i, (hβ i).1, (hβ i).2, hc i⟩
  -- Step 3: Find record time `h` for `φ < N` via iterated `interchange_lemma`
  have hh_exists : ∃ h : ℕ,
      (φ < N → 0 < h ∧ IsRecordTime N κ h ∧ recordDeficit N κ h = φ) ∧
      (φ = N → h = 0 ∧ IsRecordTime N κ h ∧ recordDeficit N κ h = φ) := by
    by_cases hφ_lt : φ < N
    · have hI_lt := hs_lt hφ_lt
      let poly_sh : Polygon ℂ N := ⟨fun k ↦ poly (k + Fin.ofNat N φ)⟩
      let β_sh : Fin N → ℝ := fun k ↦ β (k + Fin.ofNat N φ)
      have ⟨hsp_sh, hhull_sh⟩ := isStrictlyPosConvex_shift hsp (Fin.ofNat N φ)
      have hhull_sh' : poly_sh.hull ℝ = P' := hhull_sh.trans (hhull.trans hhull₀)
      have hβ_sh : ∀ k : Fin N, 0 ≤ β_sh k ∧ β_sh k < 1 := fun k ↦ hβ _
      have hc_sh : ∀ k : Fin N,
          ζ' * poly_sh (k - Fin.ofNat N κ) =
            β_sh k • poly_sh (k - 1) + (1 - β_sh k) • poly_sh k := fun k ↦ by
        have h1 := hc (k + Fin.ofNat N φ)
        rwa [show k + Fin.ofNat N φ - Fin.ofNat N κ = k - Fin.ofNat N κ + Fin.ofNat N φ by abel,
          show k + Fin.ofNat N φ - 1 = k - 1 + Fin.ofNat N φ by abel] at h1
      have hact_sh : ∀ k : Fin N, 0 < β_sh k ↔ (k = 0 ∨ N - φ < k.val) := fun k ↦ by
        rw [show β_sh k = β (k + Fin.ofNat N φ) from rfl, hI_lt]
        rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt hφ_lt]
        by_cases hsum : k.val + φ < N
        · rw [Nat.mod_eq_of_lt hsum]
          have h0_iff : k = 0 ↔ k.val = 0 := Fin.ext_iff
          omega
        · rw [Nat.mod_eq_sub_mod (by omega : N ≤ k.val + φ),
            Nat.mod_eq_of_lt (by have := k.isLt; omega)]
          have h0_iff : k = 0 ↔ k.val = 0 := Fin.ext_iff
          omega
      obtain ⟨hmax, _, hmax_def, _⟩ := last_record_deficit_eq_gcd (κ := κ) hN_pos
      rw [recordDeficit_def] at hmax_def
      have hex : ∃ t : ℕ, 0 < t ∧ N - φ ≤ (t * κ) % N := by
        have hmod : (hmax * κ) % N = N - δ := by
          have := Nat.mod_lt (hmax * κ) hN_pos; omega
        have hpos_mod : 0 < (hmax * κ) % N := by omega
        have hmax_pos : 0 < hmax := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos_mod
        exact ⟨hmax, hmax_pos, by omega⟩
      let h : ℕ := Nat.find hex
      have hh_spec : 0 < h ∧ N - φ ≤ (h * κ) % N := Nat.find_spec hex
      have ht_lt_h : ∀ t : ℕ, t < h → (t * κ) % N < N - φ := fun t ht ↦ by
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · simp; omega
        · exact not_le.mp fun hge ↦ Nat.find_min hex ht ⟨ht_pos, hge⟩
      let F : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ N - φ < k.val
      have h0F : (0 : Fin N) ∉ F := by simp [F]
      have hcard_F : (insert (0 : Fin N) F).card = φ := by
        have heq : insert (0 : Fin N) F = Finset.univ.filter fun k : Fin N ↦ 0 < β_sh k := by
          ext k; simp [F, hact_sh k]
        rw [heq, ← vertexBranchCount_eq_card_pos_beta hsp_sh hβ_sh hc_sh, hhull_sh']
      have hinv0 : (ζ' • poly_sh.hull ℝ) ⊆ poly_sh.hull ℝ := hhull_sh'.symm ▸ hmin'.1.2.2.1
      have hiter : ∀ t : ℕ, t ≤ h →
          ∃ (poly_t : Polygon ℂ N) (β_t : Fin N → ℝ),
            poly_t.IsStrictlyPosConvex Complex.orientation ∧
            (ζ' • poly_t.hull ℝ) ⊆ poly_t.hull ℝ ∧
            (∀ k : Fin N, 0 ≤ β_t k ∧ β_t k < 1) ∧
            (∀ k : Fin N, ζ' * poly_t (k - Fin.ofNat N κ) =
              β_t k • poly_t (k - 1) + (1 - β_t k) • poly_t k) ∧
            (∀ k : Fin N, 0 < β_t k ↔ (k = Fin.ofNat N (t * κ) ∨ N - φ < k.val)) ∧
            (0 < t → ¬ (N - φ < (t * κ) % N)) := by
        intro t; induction t with
        | zero =>
          intro _; exact ⟨poly_sh, β_sh, hsp_sh, hinv0, hβ_sh, hc_sh,
            fun k ↦ by simpa using hact_sh k, fun h0 ↦ absurd h0 (Nat.not_lt_zero _)⟩
        | succ t ih =>
          intro hth
          obtain ⟨poly_t, β_t, hsp_t, hinv_t, hβ_t, hc_t, hact_t, _⟩ := ih (by omega)
          let a_t : Fin N := Fin.ofNat N (t * κ)
          have ha_lt : a_t.val < N - φ := by simpa [a_t, Fin.val_ofNat] using ht_lt_h t (by omega)
          have hβ_at : 0 < β_t a_t := (hact_t a_t).mpr (Or.inl rfl)
          have ha1_val : (a_t + 1).val = a_t.val + 1 := by
            rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N),
              Nat.mod_eq_of_lt (by omega : a_t.val + 1 < N)]
          have hβ_at1 : β_t (a_t + 1) = 0 := by
            refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (hβ_t (a_t + 1)).1
            rcases (hact_t (a_t + 1)).mp hlt with h_eq | h_F
            · exact fin_add_one_ne (by omega) a_t h_eq
            · omega
          obtain ⟨hsp', _, _, hinv', hcard', hβ', hc', _, hcoal', _, _, hbranch_lt⟩ :=
            interchange_lemma hext' hκ1 hκN hsp_t hβ_t hc_t a_t hβ_at hβ_at1
          let poly' : Polygon ℂ N :=
            ⟨fun k ↦ if k = a_t then ζ' * poly_t (a_t - Fin.ofNat N κ) else poly_t k⟩
          let β' : Fin N → ℝ := fun k ↦
            if k = a_t then 0
            else if k = a_t + Fin.ofNat N κ then
              1 - (1 - β_t a_t) * (1 - β_t (a_t + Fin.ofNat N κ))
            else β_t k
          have hinfo' := isPolytope_hull_of_isStrictlyPosConvex hsp'
          have hbranch_ge : φ ≤ vertexBranchCount T (poly'.hull ℝ) :=
            hmin'.2.1 (poly'.hull ℝ) hinfo'.1 hinfo'.2.1 hinv' hcard'
          have haF : a_t ∉ F := by simp [F]; omega
          have hfilter_t : (Finset.univ.filter fun k : Fin N ↦ 0 < β_t k) = insert a_t F := by
            ext k; dsimp only [F, a_t]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hact_t k]
          have hbranch_t : vertexBranchCount T (poly_t.hull ℝ) = φ := by
            rw [vertexBranchCount_eq_card_pos_beta hsp_t hβ_t hc_t, hfilter_t,
              Finset.card_insert_of_notMem haF, ← Finset.card_insert_of_notMem h0F, hcard_F]
          have hβ_next0 : β_t (a_t + Fin.ofNat N κ) = 0 := by
            refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (hβ_t _).1
            have := hbranch_lt hlt; change vertexBranchCount T (poly'.hull ℝ) < _ at this
            rw [hbranch_t] at this; omega
          let a_next : Fin N := Fin.ofNat N ((t + 1) * κ)
          have ha_next_eq : a_t + Fin.ofNat N κ = a_next := by
            apply Fin.ext
            simp [a_t, a_next, Fin.val_add, Nat.succ_mul]
          have ha_next_notF : ¬ (N - φ < ((t + 1) * κ) % N) := by
            intro hgt
            have hpos := (hact_t a_next).mpr (Or.inr (by simpa [a_next, Fin.val_ofNat] using hgt))
            rw [← ha_next_eq, hβ_next0] at hpos; exact lt_irrefl _ hpos
          have ha_next_ne : a_next ≠ a_t := fun h ↦ by
            have := hβ_at; rw [← h, ← ha_next_eq, hβ_next0] at this; exact lt_irrefl _ this
          refine ⟨poly', β', hsp', hinv', hβ', hc', fun k ↦ ?_, fun _ ↦ ha_next_notF⟩
          have ha_next_eq' : a_t + Fin.ofNat N κ = Fin.ofNat N ((t + 1) * κ) := ha_next_eq
          rw [← ha_next_eq] at ha_next_ne
          rw [← ha_next_eq']
          by_cases hk_at : k = a_t
          · subst hk_at; simp only [β', ↓reduceIte, lt_self_iff_false, false_iff, not_or]
            exact ⟨ha_next_ne.symm, by omega⟩
          · by_cases hk_next : k = a_t + Fin.ofNat N κ
            · subst hk_next
              have h1 : 1 - β' (a_t + Fin.ofNat N κ) = 1 - β_t a_t := by
                rw [hcoal'.2.1, hβ_next0, sub_zero, mul_one]
              exact iff_of_true (by linarith [(hβ_t a_t).1]) (Or.inl rfl)
            · have hk_eq : β' k = β_t k := by
                have := hcoal'.2.2 k hk_at hk_next; linarith
              rw [hk_eq, hact_t k]
              exact ⟨fun hor ↦ hor.elim (fun h ↦ (hk_at h).elim) Or.inr,
                fun hor ↦ hor.elim (fun h ↦ (hk_next h).elim) Or.inr⟩
      obtain ⟨_, _, _, _, _, _, _, hnotF⟩ := hiter h le_rfl
      have hmod_eq : (h * κ) % N = N - φ := by
        have := hnotF hh_spec.1; omega
      refine ⟨h, fun _ ↦ ⟨hh_spec.1, fun t ht ↦ ?_, by rw [recordDeficit_def, hmod_eq]; omega⟩,
        fun h0 ↦ by omega⟩
      rw [hmod_eq]; exact ht_lt_h t ht
    · have hφN_eq : φ = N := by omega
      exact ⟨0, fun h ↦ by omega, fun _ ↦ ⟨rfl, isRecordTime_zero N κ, by simp [hφN_eq]⟩⟩
  obtain ⟨h, hh_lt, hh_eq⟩ := hh_exists
  refine ⟨ζ', P', poly, κ, β, θζ, Φ, φ, h, hζ', hext', hmin', hsp, hhull.trans hhull₀, hκ1, hκN,
    rfl, hδ_le_φ, hφ1, hφN, hβ, hc, hhalf, hθζ_Ioo, hζ'_pol, ?_, ?_, ?_, ?_, ?_, ?_, hθζ_bd,
    hs_lt, hs_eq, hh_lt, hh_eq⟩
  · exact fun m n hmn ↦ hΦ₀_mono (by omega)
  · intro m; dsimp [Φ]; rw [show m + (N : ℤ) + (s.val : ℤ) = m + (s.val : ℤ) + (N : ℤ) by ring]
    exact hΦ₀_per _
  · intro m; dsimp [Φ]; rw [show m - 1 + (s.val : ℤ) = m + (s.val : ℤ) - 1 by ring]
    exact hΦ₀_gap _
  · intro m; have hidx : finOfInt N (m + (s.val : ℤ)) = finOfInt N m + s := by simp
    dsimp [poly, Φ]; rw [← hidx]; exact hΦ₀_pol _
  · intro m; dsimp [Φ]
    rw [show m - 1 + (s.val : ℤ) = m + (s.val : ℤ) - 1 by ring,
      show m - (κ : ℤ) + (s.val : ℤ) = m + (s.val : ℤ) - (κ : ℤ) by ring]
    exact hΦ₀_bd _
  · intro m; have hidx : finOfInt N (m + (s.val : ℤ)) = finOfInt N m + s := by simp
    dsimp [Φ, β]; rw [show m - (κ : ℤ) + (s.val : ℤ) = m + (s.val : ℤ) - (κ : ℤ) by ring,
      ← hidx]
    exact hΦ₀_eq _

end Papers.arxiv_2609_26058
