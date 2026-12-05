module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artyom Kuninets, Ekaterina Malygina,
   Evgeniy Melnichuk, "A Polynomial-Time Attack on the McEliece Cryptosystem on Elliptic Codes
   with Arbitrary Divisors", arXiv:2609.17732 (v1), https://arxiv.org/abs/2609.17732. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17732.Defs
public import Papers.arxiv_2609_17732.FiltrationAndShkuratov
public import Papers.arxiv_2609_17732.RiemannRochBases
public import Papers.arxiv_2609_17732.RiemannRochSingle

import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Recovery of Divisor `G` and §3.3 Degree-Extension Reductions (`arXiv:2609.17732v1`)

Formalization of the second half of §3.3 (`sec:our_attack`):
* `ellipticEvalVec` and the membership equivalence `ev_D(f) ∈ C_L(D, G) ↔ f ∈ L(G)` under
  `deg G + deg H < |ι|`.
* `eval_doublePointBasisFn_mem_ellipticGoppaCode_iff` (`th:my_attack_G`, `alg:attack_G`): support
  recovery under the sharp repaired bound `deg G + 2 < |ι|` (`deg G ≤ n - 3`).
* `eval_singlePointBasisFn_mem_ellipticGoppaCode_iff` (`th:my_attack_G`, `alg:attack_G`):
  multiplicity recovery `ev_D(f_s^(Q)) ∈ C_L(D, G) ↔ s ≤ v_Q(G)` under `deg G + s < |ι|`.
* `eq_of_ellipticGoppaCode_eq_of_affine_support`: uniqueness of `G` recovered from `C_L(D, G)` and
  `D` for effective divisors supported on `≥ 2` rational affine points with `2 * deg G + 1 < n`
  and `deg G ≤ n - 3`.
* `high_degree_dual_reduction` and `half_degree_puncture_and_shorten_reduction`: §3.3 remarks
  extending the attack to `deg G ≥ n/2 + 1` via dualizing and `deg G = n/2` via
  puncturing/shortening.

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17732

open TauCeti AlgebraicGeometry
open WeierstrassCurve.Affine

variable {F ι : Type*} [Field F]

/-- Evaluation vector `ev_D(f)` of an arbitrary element `f ∈ W.toAffine.FunctionField` that is
regular at all places `ellipticPlace W (P i)`. -/
def ellipticEvalVec (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (f : W.toAffine.FunctionField) (hf : ∀ i, f ∈ (ellipticPlace W (P i)).integers) : ι → F :=
  fun i ↦ (ellipticPlace W (P i)).evalAtRational (ellipticPlace_degree W (P i)) ⟨f, hf i⟩

/-- Definitional unfolding of `ellipticEvalVec`. -/
theorem ellipticEvalVec_apply (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (f : W.toAffine.FunctionField) (hf : ∀ i, f ∈ (ellipticPlace W (P i)).integers) (i : ι) :
    ellipticEvalVec W P f hf i =
      (ellipticPlace W (P i)).evalAtRational (ellipticPlace_degree W (P i)) ⟨f, hf i⟩ := by rfl

/-- Fundamental equivalence for recovering `G`: if `deg G + deg H < |ι|` (`ev_D` injective on
`L(G + H)`) and `f ∈ L(H)` avoids `P`, then `ev_D(f) ∈ C_L(D, G) ↔ f ∈ L(G)`. -/
theorem ellipticEvalVec_mem_ellipticGoppaCode_iff [Fintype ι]
    (W : WeierstrassCurve F) [W.IsElliptic]
    {P : ι → W.toAffine.Point} (hPinj : Function.Injective P)
    {G H : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0)
    (hH : ∀ i, H.coeff (ellipticPlace W (P i)) = 0)
    (hH_nonneg : 0 ≤ H) (hG_nonneg : 0 ≤ G)
    (hlt : TauCeti.Divisor.degree G + TauCeti.Divisor.degree H < (Fintype.card ι : ℤ))
    {f : W.toAffine.FunctionField} (hfH : f ∈ TauCeti.riemannRochSpace H)
    (hf_int : ∀ i, f ∈ (ellipticPlace W (P i)).integers) :
    ellipticEvalVec W P f hf_int ∈ ellipticGoppaCode W P G hG ↔
      f ∈ TauCeti.riemannRochSpace G := by
  have hGH : ∀ i, (G + H).coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_add, hG i, hH i, add_zero]
  have hinj : Function.Injective
      (TauCeti.Divisor.goppaEvalLinearMap (fun i ↦ ellipticPlace_degree W (P i)) hGH) :=
    TauCeti.Divisor.goppaEvalLinearMap_injective_of_degree_lt W.toAffine.isFunctionField
      ((ellipticPlace_injective W).comp hPinj) (fun i ↦ ellipticPlace_degree W (P i)) hGH (by
        rw [TauCeti.Divisor.degree_add]
        exact hlt)
  constructor
  · intro hc
    rw [mem_ellipticGoppaCode_iff] at hc
    obtain ⟨⟨u, hu⟩, huc⟩ := hc
    have hfGH : f ∈ TauCeti.riemannRochSpace (G + H) :=
      TauCeti.riemannRochSpace_mono (le_add_of_nonneg_left hG_nonneg) hfH
    have huGH : u ∈ TauCeti.riemannRochSpace (G + H) :=
      TauCeti.riemannRochSpace_mono (le_add_of_nonneg_right hH_nonneg) hu
    have hev : TauCeti.Divisor.goppaEvalLinearMap (fun i ↦ ellipticPlace_degree W (P i)) hGH
        ⟨f, hfGH⟩ =
        TauCeti.Divisor.goppaEvalLinearMap (fun i ↦ ellipticPlace_degree W (P i)) hGH
        ⟨u, huGH⟩ := by
      ext i
      have h1 := congrFun huc i
      rw [TauCeti.Divisor.goppaEvalLinearMap_apply] at h1
      rw [TauCeti.Divisor.goppaEvalLinearMap_apply, TauCeti.Divisor.goppaEvalLinearMap_apply]
      have hLHS : (ellipticPlace W (P i)).evalAtRational (ellipticPlace_degree W (P i))
          ⟨f, TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hGH i) hfGH⟩ =
          ellipticEvalVec W P f hf_int i := rfl
      have hRHS : (ellipticPlace W (P i)).evalAtRational (ellipticPlace_degree W (P i))
          ⟨u, TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hGH i) huGH⟩ =
          (ellipticPlace W (P i)).evalAtRational (ellipticPlace_degree W (P i))
          ⟨u, TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hG i) hu⟩ := rfl
      rw [hLHS, hRHS, h1]
    have hfu : f = u := congrArg Subtype.val (hinj hev)
    rwa [hfu]
  · intro hfG
    rw [mem_ellipticGoppaCode_iff]
    refine ⟨⟨f, hfG⟩, funext fun i ↦ ?_⟩
    rw [TauCeti.Divisor.goppaEvalLinearMap_apply]
    rfl

/-- **Support recovery test (`th:my_attack_G`, repaired with `deg G ≤ n - 3`)**: for distinct
rational affine points `Q₁, Q₂` disjoint from `P`, `0 ≤ G`, and `deg G + 2 < n`,
`ev_D(g_{1,2}) ∈ C_L(D, G) ↔ Q₁ ∈ supp G ∧ Q₂ ∈ supp G`. -/
theorem eval_doublePointBasisFn_mem_ellipticGoppaCode_iff [Fintype ι] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] {P : ι → W.toAffine.Point}
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (hG_nonneg : 0 ≤ G)
    (hdeg : TauCeti.Divisor.degree G + 2 < (Fintype.card ι : ℤ))
    {α₁ β₁ α₂ β₂ : F} (hns₁ : W.toAffine.Nonsingular α₁ β₁)
    (hns₂ : W.toAffine.Nonsingular α₂ β₂)
    (hne : Point.some α₁ β₁ hns₁ ≠ Point.some α₂ β₂ hns₂)
    (hQ₁ : ∀ i, P i ≠ .some α₁ β₁ hns₁) (hQ₂ : ∀ i, P i ≠ .some α₂ β₂ hns₂) :
    let g := doublePointBasisFn W α₁ β₁ α₂ β₂
    let H := WeilDivisor.ofPoint (ellipticPlace W (.some α₁ β₁ hns₁)) +
      WeilDivisor.ofPoint (ellipticPlace W (.some α₂ β₂ hns₂))
    have hH : ∀ i, H.coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
      rw [WeilDivisor.coeff_add,
        WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (hQ₁ i)),
        WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (hQ₂ i)), add_zero]
    have hg_int : ∀ i, g ∈ (ellipticPlace W (P i)).integers := fun i ↦
      TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hH i)
        (doublePointBasisFn_mem_riemannRochSpace W hns₁ hns₂ hne)
    ellipticEvalVec W P g hg_int ∈ ellipticGoppaCode W P G hG ↔
      1 ≤ G.coeff (ellipticPlace W (.some α₁ β₁ hns₁)) ∧
        1 ≤ G.coeff (ellipticPlace W (.some α₂ β₂ hns₂)) := by
  intro g H hH hg_int
  have hH_nonneg : 0 ≤ H := add_nonneg (WeilDivisor.ofPoint_nonneg _) (WeilDivisor.ofPoint_nonneg _)
  have hH_deg : TauCeti.Divisor.degree H = 2 := by
    dsimp only [H]
    rw [map_add, TauCeti.Divisor.degree_ofPoint, TauCeti.Divisor.degree_ofPoint,
      ellipticPlace_degree, ellipticPlace_degree]
    norm_num
  refine (ellipticEvalVec_mem_ellipticGoppaCode_iff W hPinj hG hH hH_nonneg hG_nonneg
    (by omega : TauCeti.Divisor.degree G + TauCeti.Divisor.degree H < Fintype.card ι)
    (doublePointBasisFn_mem_riemannRochSpace W hns₁ hns₂ hne) hg_int).trans ?_
  rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord (doublePointBasisFn_ne_zero W α₁ β₁ α₂ β₂)]
  constructor
  · intro hord
    have h1 := hord (ellipticPlace W (.some α₁ β₁ hns₁))
    have h2 := hord (ellipticPlace W (.some α₂ β₂ hns₂))
    rw [ellipticPlace_ord_doublePointBasisFn_fst W hns₁ hns₂ hne] at h1
    rw [ellipticPlace_ord_doublePointBasisFn_snd W hns₁ hns₂ hne] at h2
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩ Q
    rcases eq_or_ne Q (ellipticPlace W (.some α₁ β₁ hns₁)) with rfl | hQ1
    · rw [ellipticPlace_ord_doublePointBasisFn_fst W hns₁ hns₂ hne]; omega
    · rcases eq_or_ne Q (ellipticPlace W (.some α₂ β₂ hns₂)) with rfl | hQ2
      · rw [ellipticPlace_ord_doublePointBasisFn_snd W hns₁ hns₂ hne]; omega
      · have h0 := ord_doublePointBasisFn_nonneg_of_ne W hns₁ hns₂ hne hQ1 hQ2
        have hG0 : 0 ≤ G.coeff Q := hG_nonneg Q
        omega

/-- **Multiplicity recovery test (`th:my_attack_G`, repaired with `deg G + s < n`)**: for an
affine rational point `Q` disjoint from `P`, `s ≥ 2`, `0 ≤ G`, and `deg G + s < n`,
`ev_D(f_s^(Q)) ∈ C_L(D, G) ↔ s ≤ v_Q(G)`. -/
theorem eval_singlePointBasisFn_mem_ellipticGoppaCode_iff [Fintype ι] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] {P : ι → W.toAffine.Point}
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (hG_nonneg : 0 ≤ G)
    {α β : F} (hns : W.toAffine.Nonsingular α β) (hQ : ∀ i, P i ≠ .some α β hns)
    {s : ℕ} (hs : 2 ≤ s) (hdeg : TauCeti.Divisor.degree G + s < (Fintype.card ι : ℤ)) :
    let f := singlePointBasisFn W α β s
    let H := (s : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some α β hns))
    have hH : ∀ i, H.coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
      rw [WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (hQ i)), mul_zero]
    have hf_int : ∀ i, f ∈ (ellipticPlace W (P i)).integers := fun i ↦
      TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hH i)
        (singlePointBasisFn_mem_riemannRochSpace W hns hs le_rfl)
    ellipticEvalVec W P f hf_int ∈ ellipticGoppaCode W P G hG ↔
      (s : ℤ) ≤ G.coeff (ellipticPlace W (.some α β hns)) := by
  intro f H hH hf_int
  have hH_nonneg : 0 ≤ H := zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (Int.natCast_nonneg _)
  have hH_deg : TauCeti.Divisor.degree H = s := by
    dsimp only [H]
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree]
    ring
  refine (ellipticEvalVec_mem_ellipticGoppaCode_iff W hPinj hG hH hH_nonneg hG_nonneg
    (by omega : TauCeti.Divisor.degree G + TauCeti.Divisor.degree H < Fintype.card ι)
    (singlePointBasisFn_mem_riemannRochSpace W hns hs le_rfl) hf_int).trans ?_
  rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord (singlePointBasisFn_ne_zero W)]
  constructor
  · intro hord
    have h1 := hord (ellipticPlace W (.some α β hns))
    rw [ellipticPlace_ord_singlePointBasisFn_self W hns hs] at h1
    omega
  · intro hsle Q
    rcases eq_or_ne Q (ellipticPlace W (.some α β hns)) with rfl | hQP
    · rw [ellipticPlace_ord_singlePointBasisFn_self W hns hs]; omega
    · have h0 := ord_singlePointBasisFn_nonneg_of_ne W hns hs hQP
      have hG0 : 0 ≤ G.coeff Q := hG_nonneg Q
      omega

/-- **Complete recovery of `G` (`th:my_attack_G`, repaired)**: two effective divisors `G₁, G₂`
supported on `≥ 2` rational affine points disjoint from `P`, with `2 * deg G_r + 1 < n` and
`deg G_r ≤ n - 3`, generating the same elliptic Goppa code `C_L(D, G₁) = C_L(D, G₂)` are equal,
since `doublePointBasisFn` recovers `supp G` and `singlePointBasisFn` recovers all multiplicities.
-/
theorem eq_of_ellipticGoppaCode_eq_of_affine_support [Fintype ι] (W : WeierstrassCurve F)
    [W.IsElliptic] {P : ι → W.toAffine.Point} (hPinj : Function.Injective P)
    {G₁ G₂ : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG₁ : ∀ i, G₁.coeff (ellipticPlace W (P i)) = 0)
    (hG₂ : ∀ i, G₂.coeff (ellipticPlace W (P i)) = 0)
    (hG₁_nonneg : 0 ≤ G₁) (hG₂_nonneg : 0 ≤ G₂)
    (hdeg₁ : TauCeti.Divisor.degree G₁ + 2 < (Fintype.card ι : ℤ))
    (hdeg₂ : TauCeti.Divisor.degree G₂ + 2 < (Fintype.card ι : ℤ))
    (h2deg₁ : 2 * TauCeti.Divisor.degree G₁ + 1 < (Fintype.card ι : ℤ))
    (h2deg₂ : 2 * TauCeti.Divisor.degree G₂ + 1 < (Fintype.card ι : ℤ))
    (hsupp₁ : ∀ Q : TauCeti.Place F W.toAffine.FunctionField, 0 < G₁.coeff Q →
      ∃ (α β : F) (hns : W.toAffine.Nonsingular α β), Q = ellipticPlace W (.some α β hns))
    (hsupp₂ : ∀ Q : TauCeti.Place F W.toAffine.FunctionField, 0 < G₂.coeff Q →
      ∃ (α β : F) (hns : W.toAffine.Nonsingular α β), Q = ellipticPlace W (.some α β hns))
    (htwo₁ : 2 ≤ (G₁.support).card) (htwo₂ : 2 ≤ (G₂.support).card)
    (hcode : ellipticGoppaCode W P G₁ hG₁ = ellipticGoppaCode W P G₂ hG₂) :
    G₁ = G₂ := by
  classical
  have hcoeff_pos : ∀ {G_a G_b : TauCeti.Divisor F W.toAffine.FunctionField}
      (hGa : ∀ i, G_a.coeff (ellipticPlace W (P i)) = 0)
      (hGb : ∀ i, G_b.coeff (ellipticPlace W (P i)) = 0),
      0 ≤ G_a → 0 ≤ G_b →
      TauCeti.Divisor.degree G_a + 2 < (Fintype.card ι : ℤ) →
      TauCeti.Divisor.degree G_b + 2 < (Fintype.card ι : ℤ) →
      (∀ Q, 0 < G_a.coeff Q →
        ∃ (α β : F) (hns : W.toAffine.Nonsingular α β), Q = ellipticPlace W (.some α β hns)) →
      2 ≤ G_a.support.card →
      ellipticGoppaCode W P G_a hGa = ellipticGoppaCode W P G_b hGb →
      ∀ Q, 0 < G_a.coeff Q → 0 < G_b.coeff Q := by
    intro G_a G_b hGa hGb hGa0 hGb0 hdA hdB hsA hcard heq Q hQ
    obtain ⟨Q', hQ'mem, hQQ'⟩ := Finset.exists_mem_ne hcard Q
    have hQ' : 0 < G_a.coeff Q' := by
      have hne0 : G_a.coeff Q' ≠ 0 := Finsupp.mem_support_iff.mp hQ'mem
      have hnonneg : 0 ≤ G_a.coeff Q' := hGa0 Q'
      omega
    obtain ⟨α₁, β₁, hns₁, rfl⟩ := hsA Q hQ
    obtain ⟨α₂, β₂, hns₂, rfl⟩ := hsA Q' hQ'
    have hne : Point.some α₁ β₁ hns₁ ≠ Point.some α₂ β₂ hns₂ := fun h ↦
      hQQ' (congrArg (ellipticPlace W) h).symm
    have hP₁ : ∀ i, P i ≠ .some α₁ β₁ hns₁ := fun i h ↦ by
      have hc := hGa i
      rw [h] at hc
      omega
    have hP₂ : ∀ i, P i ≠ .some α₂ β₂ hns₂ := fun i h ↦ by
      have hc := hGa i
      rw [h] at hc
      omega
    have ha := (eval_doublePointBasisFn_mem_ellipticGoppaCode_iff W hPinj hGa hGa0 hdA
      hns₁ hns₂ hne hP₁ hP₂).mpr ⟨by omega, by omega⟩
    rw [heq] at ha
    have hb := (eval_doublePointBasisFn_mem_ellipticGoppaCode_iff W hPinj hGb hGb0 hdB
      hns₁ hns₂ hne hP₁ hP₂).mp ha
    omega
  have hsupp_eq : ∀ Q, 0 < G₁.coeff Q ↔ 0 < G₂.coeff Q := fun Q ↦
    ⟨hcoeff_pos hG₁ hG₂ hG₁_nonneg hG₂_nonneg hdeg₁ hdeg₂ hsupp₁ htwo₁ hcode Q,
     hcoeff_pos hG₂ hG₁ hG₂_nonneg hG₁_nonneg hdeg₂ hdeg₁ hsupp₂ htwo₂ hcode.symm Q⟩
  have hle : ∀ {G_a G_b : TauCeti.Divisor F W.toAffine.FunctionField}
      (hGa : ∀ i, G_a.coeff (ellipticPlace W (P i)) = 0)
      (hGb : ∀ i, G_b.coeff (ellipticPlace W (P i)) = 0),
      0 ≤ G_a → 0 ≤ G_b →
      2 * TauCeti.Divisor.degree G_a + 1 < (Fintype.card ι : ℤ) →
      2 * TauCeti.Divisor.degree G_b + 1 < (Fintype.card ι : ℤ) →
      (∀ Q, 0 < G_a.coeff Q →
        ∃ (α β : F) (hns : W.toAffine.Nonsingular α β), Q = ellipticPlace W (.some α β hns)) →
      (∀ Q, 0 < G_a.coeff Q → 0 < G_b.coeff Q) →
      ellipticGoppaCode W P G_a hGa = ellipticGoppaCode W P G_b hGb →
      G_a ≤ G_b := by
    intro G_a G_b hGa hGb hGa0 hGb0 h2A h2B hsA hpos heq Q
    change G_a.coeff Q ≤ G_b.coeff Q
    by_cases hQ : 0 < G_a.coeff Q
    · obtain ⟨α, β, hns, rfl⟩ := hsA Q hQ
      have hQb := hpos _ hQ
      by_cases hk1 : G_a.coeff (ellipticPlace W (.some α β hns)) = 1
      · change 1 ≤ G_b.coeff (ellipticPlace W (.some α β hns)) at hQb
        omega
      · have hk2 : 2 ≤ G_a.coeff (ellipticPlace W (.some α β hns)) := by omega
        set s : ℕ := (G_a.coeff (ellipticPlace W (.some α β hns))).toNat
        have hs2 : 2 ≤ s := by dsimp only [s]; omega
        have hs_eq : (s : ℤ) = G_a.coeff (ellipticPlace W (.some α β hns)) := by
          dsimp only [s]; omega
        have hP' : ∀ i, P i ≠ .some α β hns := fun i h ↦ by
          have hc := hGa i
          rw [h] at hc
          omega
        have hs_le_deg : (s : ℤ) ≤ TauCeti.Divisor.degree G_a := by
          rw [hs_eq]
          exact TauCeti.Divisor.coeff_le_degree W.toAffine.isFunctionField hGa0 _
        have hda : (Module.finrank F (ellipticGoppaCode W P G_a hGa) : ℤ) =
            TauCeti.Divisor.degree G_a :=
          intCast_finrank_ellipticGoppaCode_of_degree_lt W hPinj hGa
            (TauCeti.Divisor.degree_pos W.toAffine.isFunctionField hGa0
              (fun h0 ↦ by rw [h0] at hQ; simp at hQ)) (by omega)
        have hdb : (Module.finrank F (ellipticGoppaCode W P G_b hGb) : ℤ) =
            TauCeti.Divisor.degree G_b :=
          intCast_finrank_ellipticGoppaCode_of_degree_lt W hPinj hGb
            (TauCeti.Divisor.degree_pos W.toAffine.isFunctionField hGb0
              (fun h0 ↦ by rw [h0] at hQb; simp at hQb)) (by omega)
        have hdeg_eq : TauCeti.Divisor.degree G_a = TauCeti.Divisor.degree G_b := by
          rw [← hda, heq, hdb]
        have ha := (eval_singlePointBasisFn_mem_ellipticGoppaCode_iff W hPinj hGa hGa0 hns hP'
          hs2 (by omega)).mpr hs_eq.le
        rw [heq] at ha
        have hb := (eval_singlePointBasisFn_mem_ellipticGoppaCode_iff W hPinj hGb hGb0 hns hP'
          hs2 (by omega)).mp ha
        omega
    · have h0a : 0 ≤ G_a.coeff Q := hGa0 Q
      have h0b : 0 ≤ G_b.coeff Q := hGb0 Q
      omega
  exact le_antisymm
    (hle hG₁ hG₂ hG₁_nonneg hG₂_nonneg h2deg₁ h2deg₂ hsupp₁ (fun Q h ↦ (hsupp_eq Q).mp h) hcode)
    (hle hG₂ hG₁ hG₂_nonneg hG₁_nonneg h2deg₂ h2deg₁ hsupp₂ (fun Q h ↦ (hsupp_eq Q).mpr h)
      hcode.symm)

/-- §3.3 Remark (L959–961), high-degree dualizing reduction: for `n/2 + 1 ≤ deg G`, dualizing
converts `C_L(D, G)^⊥` to a unit-diagonal-scaled elliptic Goppa code `C_L(D, K + D - G)` of
degree `n - deg G ≤ n/2 - 1`. -/
theorem high_degree_dual_reduction [Fintype ι] (W : WeierstrassCurve F) [W.IsElliptic]
    (P : ι → W.toAffine.Point) (hPinj : Function.Injective P)
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0)
    (hhigh : (Fintype.card ι : ℤ) + 2 ≤ 2 * TauCeti.Divisor.degree G) :
    ∃ (K : TauCeti.Divisor F W.toAffine.FunctionField) (u : ι → Fˣ)
        (hdual : ∀ i, (K + ellipticPointDivisor W P - G).coeff (ellipticPlace W (P i)) = 0),
      (ellipticGoppaCode W P G hG).euclideanDual =
        (ellipticGoppaCode W P (K + ellipticPointDivisor W P - G) hdual).unitDiagScale u ∧
      2 * TauCeti.Divisor.degree (K + ellipticPointDivisor W P - G) + 2 ≤ (Fintype.card ι : ℤ) := by
  obtain ⟨K, u, hK, hKcoeff, hdual⟩ :=
    TauCeti.Divisor.exists_canonical_unit_euclideanDual_goppaEvalCode
      W.toAffine.isFunctionField W.toAffine.isIntegrallyClosedIn_functionField
      ((ellipticPlace_injective W).comp hPinj) (fun i ↦ ellipticPlace_degree W (P i))
  have hKdeg : TauCeti.Divisor.degree K = 0 := by
    rw [hK.degree_eq W.toAffine.isFunctionField W.toAffine.isIntegrallyClosedIn_functionField,
      W.toAffine.genus_functionField]
    norm_num
  have hcoeff : ∀ i, (K + ellipticPointDivisor W P - G).coeff (ellipticPlace W (P i)) = 0 :=
    fun i ↦ by
      have hc := TauCeti.Divisor.coeff_canonicalDivisor_add_goppaEvalDivisor_sub
        ((ellipticPlace_injective W).comp hPinj) hKcoeff hG i
      simpa only [ellipticPointDivisor_def, Function.comp_apply] using hc
  refine ⟨K, u, hcoeff, ?_, ?_⟩
  · simpa only [ellipticGoppaCode_def, ellipticPointDivisor_def] using hdual G hG
  · rw [TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_add, hKdeg,
      degree_ellipticPointDivisor]
    omega

/-- §3.3 Remark (L959–961), boundary `deg G = n/2`: puncturing at `i₀` and dualizing (or
shortening at `i₀`) reduces to length `n - 1` with dual degree `(n - 1) - n/2 = n/2 - 1`. -/
theorem half_degree_puncture_and_shorten_reduction [Fintype ι] [DecidableEq ι]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι)
    (hhalf : 2 * TauCeti.Divisor.degree G = (Fintype.card ι : ℤ)) :
    TauCeti.punctureAt (ellipticGoppaCode W P G hG) i₀ =
        ellipticGoppaCode W (P ∘ Subtype.val) G (fun j ↦ hG j.1) ∧
      TauCeti.shortenAt (ellipticGoppaCode W P G hG) i₀ =
        pFiltrationV W P hPinj G hG i₀ (-1) ∧
      2 * TauCeti.Divisor.degree (G + (-1 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P i₀))) +
          1 = (Fintype.card ({i₀}ᶜ : Set ι) : ℤ) := by
  have hcard : (Fintype.card ({i₀}ᶜ : Set ι) : ℤ) = (Fintype.card ι : ℤ) - 1 := by
    have : Fintype.card ({i₀}ᶜ : Set ι) = Fintype.card ι - 1 := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.mem_compl_iff {i₀} x),
        Fintype.card_subtype_compl]
      simp
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
    omega
  refine ⟨?_, (pFiltrationV_neg_one W P hPinj hG i₀).symm, ?_⟩
  · rw [ellipticGoppaCode_def, ellipticGoppaCode_def, TauCeti.Divisor.punctureAt_goppaEvalCode]
  · rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
      ellipticPlace_degree]
    omega

end Papers.arxiv_2609_17732

end
