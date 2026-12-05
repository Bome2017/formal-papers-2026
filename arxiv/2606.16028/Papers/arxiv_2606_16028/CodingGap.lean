/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Dittrich, Oliver Potocki, Philipp
   Grohs, "The Information-Theoretic Benefit of Shared Representations under Orthogonality
   Constraints", arXiv:2606.16028 (v1), https://arxiv.org/abs/2606.16028v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16028.WaveletBounds
public import Papers.arxiv_2606_16028.WalshModes

import all Papers.arxiv_2606_16028.Defs
import all Papers.arxiv_2606_16028.Basis
import Mathlib.Tactic.Positivity

/-!
# Separation Between Separate and Joint Coding (`thm:wavelet_separated`, `thm:wavelet_joint`)

Formalizes the bridge between finite-bit codecs and projective discretization maps, the minimax
distortion lower bound for separate coding (`thm:wavelet_separated`), and the explicit joint
truncation codec and distortion upper bound (`thm:wavelet_joint`) from `arXiv:2606.16028v1`.
The multitask gap comparison (`thm:approximation_gap`) lives in `MinimaxGap.lean` and
`ApproximationGap.lean`.

## Main declarations

* `Papers.arxiv_2606_16028.Codec.worstDistortion_ge_projError`,
  `Papers.arxiv_2606_16028.projCodec`,
  `Papers.arxiv_2606_16028.SeparateCodec.worstDistortion_eq_iSup`,
  `Papers.arxiv_2606_16028.sepMinimaxDistortion_eq_iSup`: codec-to-discretization bridge and
  coordinatewise minimax characterization of separate coding.
* `Papers.arxiv_2606_16028.wavelet_separated`: separate coding lower bound
  (`thm:wavelet_separated`).
* `Papers.arxiv_2606_16028.jointTruncElem`,
  `Papers.arxiv_2606_16028.jointTruncationCodec`,
  `Papers.arxiv_2606_16028.wavelet_joint`: explicit joint truncation codec and upper bound
  (`thm:wavelet_joint`).

## References

* `main.tex` (Section 3.2, `thm:wavelet_separated`,
  `thm:wavelet_joint`, lines 964–1180).
-/

public section

namespace Papers.arxiv_2606_16028

open MeasureTheory Set

private lemma waveletPartial_congr {N : ℕ} {b₁ b₂ : SignSeq}
    (hb : ∀ l < N, ∀ m, b₁ l m = b₂ l m) (x : ℝ) :
    waveletPartial N b₁ x = waveletPartial N b₂ x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [waveletPartial_succ, waveletPartial_succ,
      ih (fun l hl m ↦ hb l (Nat.lt_succ_of_lt hl) m), waveletLevel_def, waveletLevel_def]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hb N (Nat.lt_succ_self N) m]

/-! ### 1. Codec–Discretization Bridge and Separate Minimax Reduction -/

lemma finite_range_decode {X : Type*} {S : Set X} {B : ℕ} (c : Codec X S B) :
    (Set.range c.decode).Finite :=
  Set.finite_range c.decode

lemma nonempty_range_decode {X : Type*} {S : Set X} {B : ℕ} (c : Codec X S B) :
    (Set.range c.decode).Nonempty :=
  ⟨c.decode (fun _ ↦ false), ⟨fun _ ↦ false, rfl⟩⟩

lemma ncard_range_decode_le {X : Type*} {S : Set X} {B : ℕ} (c : Codec X S B) :
    (Set.range c.decode).ncard ≤ 2 ^ B := by
  classical
  have heq : Set.range c.decode = ((Finset.univ.image c.decode : Finset X) : Set X) := by
    ext y
    simp
  rw [heq, Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

private lemma bddAbove_codec_dist {X : Type*} [NormedAddCommGroup X] {S : Set X} {B : ℕ}
    (hbdd : BddAbove (Set.range fun x : S ↦ ‖(x : X)‖)) (c : Codec X S B) :
    BddAbove (Set.range fun x : S ↦ ‖(x : X) - c.apply x‖) := by
  rcases hbdd with ⟨R, hR⟩
  have hfin : (Set.range c.decode).Finite := finite_range_decode c
  have hne : (Set.range c.decode).Nonempty := nonempty_range_decode c
  obtain ⟨y₀, _, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun y : X ↦ ‖y‖)
    (by simpa [Set.Finite.toFinset_nonempty] using hne)
  refine ⟨R + ‖y₀‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx : ‖(x : X)‖ ≤ R := hR ⟨x, rfl⟩
  have hy : ‖c.apply x‖ ≤ ‖y₀‖ :=
    hmax (c.apply x) (hfin.mem_toFinset.mpr (c.apply_mem_range_decode x))
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

private lemma bddAbove_codec_dist_iff_bddAbove_proj {X : Type*} [NormedAddCommGroup X]
    {S : Set X} {B : ℕ} (c : Codec X S B) :
    BddAbove (Set.range fun x : S ↦ ‖(x : X) - c.apply x‖) ↔
      BddAbove (Set.range fun x : S ↦ ‖(x : X) - projDiscretization (Set.range c.decode) x‖) := by
  have hfin : (Set.range c.decode).Finite := finite_range_decode c
  have hne : (Set.range c.decode).Nonempty := nonempty_range_decode c
  obtain ⟨y₀, _, hy₀_max⟩ := Finset.exists_max_image hfin.toFinset (fun y : X ↦ ‖y‖)
    (by simpa [Set.Finite.toFinset_nonempty] using hne)
  have hdec_le : ∀ y ∈ Set.range c.decode, ‖y‖ ≤ ‖y₀‖ :=
    fun y hy ↦ hy₀_max y (hfin.mem_toFinset.mpr hy)
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hproj := norm_sub_projDiscretization_le hfin hne x.1 (c.apply_mem_range_decode x)
    exact hproj.trans (hR ⟨x, rfl⟩)
  · rintro ⟨R, hR⟩
    refine ⟨R + ‖y₀‖ + ‖y₀‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx_le : ‖(x : X)‖ ≤ R + ‖y₀‖ := by
      have hp : projDiscretization (Set.range c.decode) x.1 ∈ Set.range c.decode :=
        projDiscretization_mem hfin hne x.1
      have h1 : ‖(x : X) - projDiscretization (Set.range c.decode) x.1‖ ≤ R := hR ⟨x, rfl⟩
      have h2 : ‖projDiscretization (Set.range c.decode) x.1‖ ≤ ‖y₀‖ := hdec_le _ hp
      calc ‖(x : X)‖
          = ‖((x : X) - projDiscretization (Set.range c.decode) x.1) +
              projDiscretization (Set.range c.decode) x.1‖ := by rw [sub_add_cancel]
        _ ≤ ‖(x : X) - projDiscretization (Set.range c.decode) x.1‖ +
              ‖projDiscretization (Set.range c.decode) x.1‖ := norm_add_le _ _
        _ ≤ R + ‖y₀‖ := add_le_add h1 h2
    have hca : ‖c.apply x‖ ≤ ‖y₀‖ := hdec_le _ (c.apply_mem_range_decode x)
    exact (norm_sub_le _ _).trans (by linarith)

/-- Projective error on `Set.range c.decode` is at most `c.worstDistortion`. -/
theorem Codec.worstDistortion_ge_projError {X : Type*} [NormedAddCommGroup X] {S : Set X} {B : ℕ}
    (hneS : S.Nonempty) (c : Codec X S B) :
    projError S (Set.range c.decode) ≤ c.worstDistortion := by
  have : Nonempty S := hneS.to_subtype
  have hfin := finite_range_decode c
  have hne := nonempty_range_decode c
  by_cases hbdd : BddAbove (Set.range fun x : S ↦ ‖(x : X) - c.apply x‖)
  · refine ciSup_le fun x ↦ ?_
    have hle : ‖(x : X) - projDiscretization (Set.range c.decode) x‖ ≤ ‖(x : X) - c.apply x‖ :=
      norm_sub_projDiscretization_le hfin hne x.1 (c.apply_mem_range_decode x)
    exact hle.trans (c.norm_sub_apply_le_worstDistortion hbdd x)
  · have hnbdd : ¬ BddAbove
        (Set.range fun x : S ↦ ‖(x : X) - projDiscretization (Set.range c.decode) x‖) :=
      fun h ↦ hbdd ((bddAbove_codec_dist_iff_bddAbove_proj c).mpr h)
    change (⨆ x : S, ‖(x : X) - projDiscretization (Set.range c.decode) x‖) ≤
      c.worstDistortion
    rw [Codec.worstDistortion_def, Real.iSup_of_not_bddAbove hnbdd,
      Real.iSup_of_not_bddAbove hbdd]

private noncomputable def projCodecEmbed {X : Type*} {C : Set X} {B : ℕ}
    (hfin : C.Finite) (hcard : C.ncard ≤ 2 ^ B) : hfin.toFinset → (Fin B → Bool) := by
  classical
  have hcardC : hfin.toFinset.card ≤ 2 ^ B := by
    rwa [← Set.ncard_eq_toFinset_card C hfin]
  let eC : hfin.toFinset ≃ Fin hfin.toFinset.card := hfin.toFinset.equivFin
  let eB : (Fin B → Bool) ≃ Fin (2 ^ B) := Fintype.equivFinOfCardEq (by simp)
  exact fun y ↦ eB.symm (Fin.castLE hcardC (eC y))

private lemma projCodecEmbed_injective {X : Type*} {C : Set X} {B : ℕ}
    (hfin : C.Finite) (hcard : C.ncard ≤ 2 ^ B) :
    Function.Injective (projCodecEmbed hfin hcard) := by
  classical
  dsimp only [projCodecEmbed]
  intro y₁ y₂ h
  have h1 := (Fintype.equivFinOfCardEq (α := Fin B → Bool) (by simp)).symm.injective h
  have h2 := Fin.castLE_injective _ h1
  exact hfin.toFinset.equivFin.injective h2

/-- Build a `B`-bit codec implementing projective discretization onto `C` when `C.ncard ≤ 2^B`. -/
noncomputable def projCodec {X : Type*} [NormedAddCommGroup X] (S : Set X) {C : Set X} {B : ℕ}
    (hfin : C.Finite) (hne : C.Nonempty) (hcard : C.ncard ≤ 2 ^ B) : Codec X S B := by
  classical
  exact
    { encode := fun x ↦
        projCodecEmbed hfin hcard
          ⟨projDiscretization C x.1, hfin.mem_toFinset.mpr (projDiscretization_mem hfin hne x.1)⟩
      decode := fun bits ↦
        if h : ∃ y : hfin.toFinset, projCodecEmbed hfin hcard y = bits then
          (Classical.choose h).1
        else Classical.choose hne }

@[simp]
lemma projCodec_apply {X : Type*} [NormedAddCommGroup X] (S : Set X) {C : Set X} {B : ℕ}
    (hfin : C.Finite) (hne : C.Nonempty) (hcard : C.ncard ≤ 2 ^ B) (x : S) :
    (projCodec S hfin hne hcard).apply x = projDiscretization C x.1 := by
  classical
  rw [Codec.apply_def]
  dsimp only [projCodec]
  set y : hfin.toFinset :=
    ⟨projDiscretization C x.1, hfin.mem_toFinset.mpr (projDiscretization_mem hfin hne x.1)⟩
  have hex : ∃ y' : hfin.toFinset, projCodecEmbed hfin hcard y' = projCodecEmbed hfin hcard y :=
    ⟨y, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg Subtype.val (projCodecEmbed_injective hfin hcard (Classical.choose_spec hex))

lemma projCodec_worstDistortion {X : Type*} [NormedAddCommGroup X] (S : Set X) {C : Set X} {B : ℕ}
    (hfin : C.Finite) (hne : C.Nonempty) (hcard : C.ncard ≤ 2 ^ B) :
    (projCodec S hfin hne hcard).worstDistortion = projError S C := by
  rw [Codec.worstDistortion_def]
  change (⨆ x : S, ‖(x : X) - (projCodec S hfin hne hcard).apply x‖) =
    ⨆ x : S, ‖(x : X) - projDiscretization C x‖
  refine iSup_congr fun x ↦ ?_
  rw [projCodec_apply]

private lemma coordLp_sub {M : ℕ} (f g : Lp (Fin M → ℝ) ⊤ unitMeasure) (j : Fin M) :
    coordLp (f - g) j = coordLp f j - coordLp g j := by
  ext1
  have h1 := coordLp_ae_eq (f - g) j
  have h2 := coordLp_ae_eq f j
  have h3 := coordLp_ae_eq g j
  have hs1 : ((f - g : Lp (Fin M → ℝ) ⊤ unitMeasure) : ℝ → Fin M → ℝ) =ᵐ[unitMeasure]
      fun x ↦ f x - g x := Lp.coeFn_sub f g
  have hs2 : ((coordLp f j - coordLp g j : Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ coordLp f j x - coordLp g j x := Lp.coeFn_sub _ _
  filter_upwards [h1, h2, h3, hs1, hs2] with x hx1 hx2 hx3 hxs1 hxs2
  rw [hx1, hxs1, Pi.sub_apply, hxs2, hx2, hx3]

lemma SeparateCodec.worstDistortion_eq_iSup {M : ℕ} [NeZero M]
    {H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure)} {n : Fin M → ℕ}
    (hne : H.Nonempty)
    (hbdd : BddAbove (Set.range fun h : H ↦ ‖(h : Lp (Fin M → ℝ) ⊤ unitMeasure)‖))
    (c : SeparateCodec M H n) :
    SeparateCodec.worstDistortion c = ⨆ j : Fin M, (c j).worstDistortion := by
  have : Nonempty H := hne.to_subtype
  have hbdd_j : ∀ j : Fin M,
      BddAbove (Set.range fun g : marginalSet H j ↦ ‖(g : Lp ℝ ⊤ unitMeasure)‖) := by
    rcases hbdd with ⟨R, hR⟩
    intro j
    refine ⟨R, ?_⟩
    rintro _ ⟨⟨g, h, hh, rfl⟩, rfl⟩
    exact (norm_coordLp_le h j).trans (hR ⟨⟨h, hh⟩, rfl⟩)
  have hbdd_cj : ∀ j : Fin M,
      BddAbove (Set.range fun g : marginalSet H j ↦ ‖(g : Lp ℝ ⊤ unitMeasure) - (c j).apply g‖) :=
    fun j ↦ bddAbove_codec_dist (hbdd_j j) (c j)
  have hbdd_pair : ∀ h : H, ∀ j : Fin M,
      ‖coordLp h.1 j - (c j).apply ⟨coordLp h.1 j, mem_marginalSet h.2 j⟩‖ ≤
        ⨆ j' : Fin M, (c j').worstDistortion := by
    intro h j
    have h1 : ‖coordLp h.1 j - (c j).apply ⟨coordLp h.1 j, mem_marginalSet h.2 j⟩‖ ≤
        (c j).worstDistortion :=
      (c j).norm_sub_apply_le_worstDistortion (hbdd_cj j) ⟨coordLp h.1 j, mem_marginalSet h.2 j⟩
    exact h1.trans (le_ciSup (f := fun j' : Fin M ↦ (c j').worstDistortion)
      (Finite.bddAbove_range _) j)
  refine le_antisymm ?_ ?_
  · change (⨆ h : H, ‖(h : Lp (Fin M → ℝ) ⊤ unitMeasure) - c.apply h‖) ≤ _
    refine ciSup_le fun h ↦ ?_
    rw [norm_lp_pi_eq_sup]
    refine ciSup_le fun j ↦ ?_
    rw [coordLp_sub, SeparateCodec.coord_apply]
    exact hbdd_pair h j
  · refine ciSup_le fun j ↦ ?_
    have : Nonempty (marginalSet H j) := let ⟨h, hh⟩ := hne; ⟨⟨coordLp h j, mem_marginalSet hh j⟩⟩
    rw [Codec.worstDistortion_def]
    refine ciSup_le fun g ↦ ?_
    rcases g with ⟨g, h, hh, rfl⟩
    have hle_j : ‖coordLp h j - (c j).apply ⟨coordLp h j, mem_marginalSet hh j⟩‖ ≤
        ‖h - c.apply ⟨h, hh⟩‖ := by
      have hsub := norm_coordLp_le (h - c.apply ⟨h, hh⟩) j
      rwa [coordLp_sub, SeparateCodec.coord_apply] at hsub
    have hbdd_c : BddAbove (Set.range fun x : H ↦
        ‖(x : Lp (Fin M → ℝ) ⊤ unitMeasure) - c.apply x‖) := by
      refine ⟨⨆ j' : Fin M, (c j').worstDistortion, ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp only
      rw [norm_lp_pi_eq_sup]
      refine ciSup_le fun j' ↦ ?_
      rw [coordLp_sub, SeparateCodec.coord_apply]
      exact hbdd_pair x j'
    exact hle_j.trans (le_ciSup hbdd_c ⟨h, hh⟩)

lemma sepMinimaxDistortion_eq_iSup {M : ℕ} [NeZero M]
    {H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure)} {n : Fin M → ℕ}
    (hne : H.Nonempty)
    (hbdd : BddAbove (Set.range fun h : H ↦ ‖(h : Lp (Fin M → ℝ) ⊤ unitMeasure)‖)) :
    sepMinimaxDistortion M H n =
      ⨆ j : Fin M, minimaxDistortion (Lp ℝ ⊤ unitMeasure) (marginalSet H j) (n j) := by
  have hne_c : ∀ j : Fin M, Nonempty (Codec (Lp ℝ ⊤ unitMeasure) (marginalSet H j) (n j)) :=
    fun j ↦ ⟨⟨fun _ _ ↦ false, fun _ ↦ 0⟩⟩
  have hne_sep : Nonempty (SeparateCodec M H n) := ⟨fun j ↦ Classical.arbitrary _⟩
  have hne_marg : ∀ j : Fin M, (marginalSet H j).Nonempty := fun j ↦
    let ⟨h, hh⟩ := hne
    ⟨coordLp h j, mem_marginalSet hh j⟩
  have hnonneg_c : ∀ j (cj : Codec (Lp ℝ ⊤ unitMeasure) (marginalSet H j) (n j)),
      0 ≤ cj.worstDistortion := fun j cj ↦ by
    have : Nonempty (marginalSet H j) := (hne_marg j).to_subtype
    rw [Codec.worstDistortion_def]
    exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hbdd_min : ∀ j : Fin M,
      BddBelow (Set.range fun cj : Codec (Lp ℝ ⊤ unitMeasure) (marginalSet H j) (n j) ↦
        cj.worstDistortion) := fun j ↦ ⟨0, by rintro _ ⟨cj, rfl⟩; exact hnonneg_c j cj⟩
  have hbdd_sep : BddBelow (Set.range fun c : SeparateCodec M H n ↦
      SeparateCodec.worstDistortion c) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c, rfl⟩
    dsimp only
    rw [SeparateCodec.worstDistortion_eq_iSup hne hbdd c]
    exact Real.iSup_nonneg fun j ↦ hnonneg_c j (c j)
  refine le_antisymm ?_ ?_
  · set S := ⨆ j : Fin M, minimaxDistortion (Lp ℝ ⊤ unitMeasure) (marginalSet H j) (n j)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hpick : ∀ j : Fin M,
        ∃ cj : Codec (Lp ℝ ⊤ unitMeasure) (marginalSet H j) (n j),
          cj.worstDistortion < S + ε := by
      intro j
      have hlt : minimaxDistortion (Lp ℝ ⊤ unitMeasure) (marginalSet H j) (n j) < S + ε := by
        have hle : minimaxDistortion (Lp ℝ ⊤ unitMeasure) (marginalSet H j) (n j) ≤ S :=
          le_ciSup (f := fun j' : Fin M ↦
            minimaxDistortion (Lp ℝ ⊤ unitMeasure) (marginalSet H j') (n j'))
            (Finite.bddAbove_range _) j
        linarith
      rw [minimaxDistortion_def] at hlt
      exact exists_lt_of_ciInf_lt hlt
    choose c hc using hpick
    have hci : sepMinimaxDistortion M H n ≤
        SeparateCodec.worstDistortion (c : SeparateCodec M H n) :=
      ciInf_le hbdd_sep c
    rw [SeparateCodec.worstDistortion_eq_iSup hne hbdd c] at hci
    exact hci.trans (ciSup_le fun j ↦ (hc j).le)
  · refine ciSup_le fun j ↦ ?_
    refine le_ciInf fun c ↦ ?_
    rw [SeparateCodec.worstDistortion_eq_iSup hne hbdd c]
    have hmin : minimaxDistortion (Lp ℝ ⊤ unitMeasure) (marginalSet H j) (n j) ≤
        (c j).worstDistortion := by
      rw [minimaxDistortion_def]
      exact ciInf_le (hbdd_min j) (c j)
    exact hmin.trans (le_ciSup (f := fun j' : Fin M ↦ (c j').worstDistortion)
      (Finite.bddAbove_range _) j)

private lemma orthTargetElem_eq {M : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (b : SignSeq) :
    orthTargetElem M W hW b =
      vecOfCoords fun j ↦
        let idx : Fin (2 ^ targetLevel M) := Fin.castLE (le_two_pow_targetLevel M) j
        (memLp_sawtoothWalsh_comp hW idx b).toLp
          (fun x ↦ sawtoothWalsh (targetLevel M) W idx (waveletSeries b x)) := rfl

lemma norm_orthTargetElem_le {M : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (b : SignSeq) :
    ‖orthTargetElem M W hW b‖ ≤ Real.sqrt 3 := by
  refine norm_lp_top_le_of_ae_bound _ (by positivity) ?_
  rw [orthTargetElem_eq]
  filter_upwards [vecOfCoords_ae_eq (fun j : Fin M ↦
    let idx : Fin (2 ^ targetLevel M) := Fin.castLE (le_two_pow_targetLevel M) j
    (memLp_sawtoothWalsh_comp hW idx b).toLp
      (fun x ↦ sawtoothWalsh (targetLevel M) W idx (waveletSeries b x))),
    ae_all_iff.mpr (fun j : Fin M ↦
      MemLp.coeFn_toLp
        (memLp_sawtoothWalsh_comp hW (Fin.castLE (le_two_pow_targetLevel M) j) b))]
    with x hx hcomp
  rw [hx, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [hcomp j, Real.norm_eq_abs]
  exact abs_sawtoothWalsh_le hW _ (waveletSeries b x)

lemma orthTargetClass_nonempty (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) :
    (orthTargetClass M W hW).Nonempty :=
  ⟨orthTargetElem M W hW (fun _ _ ↦ true), ⟨_, rfl⟩⟩

lemma bddAbove_norm_orthTargetClass (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) :
    BddAbove (Set.range fun h : orthTargetClass M W hW ↦
      ‖(h : Lp (Fin M → ℝ) ⊤ unitMeasure)‖) := by
  refine ⟨Real.sqrt 3, ?_⟩
  rintro _ ⟨⟨h, b, rfl⟩, rfl⟩
  exact norm_orthTargetElem_le W hW b

lemma coordLp_orthTargetElem {M : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (b : SignSeq) (j : Fin M) :
    coordLp (orthTargetElem M W hW b) j =
      sawtoothWalshCompLp (targetLevel M) W (Fin.castLE (le_two_pow_targetLevel M) j) b := by
  rw [orthTargetElem_eq, coordLp_vecOfCoords]
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (memLp_sawtoothWalsh_comp hW
      (Fin.castLE (le_two_pow_targetLevel M) j) b),
    sawtoothWalshCompLp_ae_eq (targetLevel M) W (Fin.castLE (le_two_pow_targetLevel M) j) b]
    with x hx1 hx2
  rw [hx1, hx2]

private lemma mem_dyadicU_div_of_le {L l : ℕ} (hLl : L ≤ l) {m : Fin (2 ^ l)} {x : ℝ}
    (hx : x ∈ dyadicU l m.val) :
    m.val / 2 ^ (l - L) < 2 ^ L ∧ x ∈ dyadicU L (m.val / 2 ^ (l - L)) := by
  have hpow : 2 ^ l = 2 ^ L * 2 ^ (l - L) := by rw [← pow_add, Nat.add_sub_of_le hLl]
  have hm_lt : m.val / 2 ^ (l - L) < 2 ^ L := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) (l - L)), ← hpow]
    exact m.isLt
  refine ⟨hm_lt, ?_⟩
  rw [mem_dyadicU] at hx ⊢
  set d := l - L
  have hdiv1 : ((m.val / 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ d ≤ (m.val : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self m.val (2 ^ d)
  have hdiv2 : (m.val : ℝ) + 1 ≤ (((m.val / 2 ^ d : ℕ) : ℝ) + 1) * (2 : ℝ) ^ d := by
    have hposd : 0 < 2 ^ d := by positivity
    have hlt : m.val < (m.val / 2 ^ d + 1) * 2 ^ d := by
      have hdm := Nat.div_add_mod m.val (2 ^ d)
      have hml := Nat.mod_lt m.val hposd
      nlinarith
    exact_mod_cast hlt
  have hl : -(L : ℤ) = (d : ℤ) + -(l : ℤ) := by
    have : l = L + d := (Nat.add_sub_of_le hLl).symm
    omega
  have hpowR : (2 : ℝ) ^ (-(L : ℤ)) = (2 : ℝ) ^ d * (2 : ℝ) ^ (-(l : ℤ)) := by
    rw [hl, zpow_add₀ (by norm_num), zpow_natCast]
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
  rw [hpowR]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hdiv1 hpos2.le, hx.1],
    by linarith [mul_le_mul_of_nonneg_right hdiv2 hpos2.le, hx.2]⟩

private lemma waveletLevel_eq_single_on_dyadicU {l : ℕ} {b : SignSeq} {m : Fin (2 ^ l)} {x : ℝ}
    (hx : x ∈ dyadicU l m.val) :
    waveletLevel l b x = signVal (b l m) * haarChild l m.val x := by
  rw [waveletLevel_def]
  exact Finset.sum_eq_single m
    (fun m' _ hm' ↦ by
      rw [haarChild_eq_zero_of_notMem fun hxm' ↦
        Set.disjoint_left.mp (dyadicU_disjoint (Fin.val_ne_of_ne hm')) hxm' hx, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)

private noncomputable def twistSign (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (idx : Fin (2 ^ L)) (b : SignSeq) : SignSeq :=
  fun l m ↦
    if l < L then b l m
    else
      let x₀ : ℝ := (m.val : ℝ) * (2 : ℝ) ^ (-(l : ℤ))
      if walshStretched L W idx (waveletPartial L b x₀) < 0 then !(b l m) else b l m

private lemma waveletPartial_twistSign_eq (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (idx : Fin (2 ^ L)) (b : SignSeq) {k : ℕ} (hk : k ≤ L) (x : ℝ) :
    waveletPartial k (twistSign L W idx b) x = waveletPartial k b x :=
  waveletPartial_congr (fun l hl _ ↦ by simp [twistSign, hl.trans_le hk]) x

private lemma twistSign_involutive (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (idx : Fin (2 ^ L)) (b : SignSeq) :
    twistSign L W idx (twistSign L W idx b) = b := by
  ext l m
  by_cases hl : l < L
  · simp [twistSign, hl]
  · simp only [twistSign, hl, ↓reduceIte,
      waveletPartial_twistSign_eq L W idx b le_rfl]
    split_ifs <;> simp

private lemma walshStretched_waveletPartial_sq_ae_one {L : ℕ}
    {W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ} (hW : W.IsHadamard) (idx : Fin (2 ^ L))
    (b : SignSeq) :
    ∀ᵐ x ∂unitMeasure, (walshStretched L W idx (waveletPartial L b x)) ^ 2 = 1 := by
  have hIco : ∀ᵐ x ∂unitMeasure, x ∈ Set.Ico (0 : ℝ) 1 := by
    rw [unitMeasure_eq_restrict_Ico]
    exact ae_restrict_mem measurableSet_Ico
  filter_upwards [hIco] with x hx
  have hx' := hx
  have hex : ∃ q : Fin (2 ^ L), x ∈ dyadicU L q.val := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hmul0 : 0 ≤ (2 : ℝ) ^ L * x := mul_nonneg hpos.le hx'.1
    have hmul1 : (2 : ℝ) ^ L * x < (2 : ℝ) ^ L := by simpa using mul_lt_mul_of_pos_left hx'.2 hpos
    have hfl0 : (0 : ℤ) ≤ ⌊(2 : ℝ) ^ L * x⌋ := Int.floor_nonneg.mpr hmul0
    have hlt : ⌊(2 : ℝ) ^ L * x⌋.toNat < 2 ^ L := by
      have hfl : (⌊(2 : ℝ) ^ L * x⌋ : ℝ) < (2 : ℝ) ^ L := (Int.floor_le _).trans_lt hmul1
      have hfl2 : (⌊(2 : ℝ) ^ L * x⌋.toNat : ℝ) < ((2 ^ L : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast, Int.toNat_of_nonneg hfl0]
        exact hfl
      exact_mod_cast hfl2
    refine ⟨⟨⌊(2 : ℝ) ^ L * x⌋.toNat, hlt⟩, ?_⟩
    rw [mem_dyadicU, zpow_neg, zpow_natCast]
    have hcast : ((⌊(2 : ℝ) ^ L * x⌋.toNat : ℕ) : ℝ) = (⌊(2 : ℝ) ^ L * x⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl0]
    rw [hcast]
    constructor
    · rw [← div_eq_mul_inv, div_le_iff₀ hpos, mul_comm]; exact Int.floor_le _
    · rw [← div_eq_mul_inv, lt_div_iff₀ hpos, mul_comm]; exact Int.lt_floor_add_one _
  rcases hex with ⟨q, hxq⟩
  rw [walshStretched_waveletPartial_on_dyadicU L W b idx q hxq]
  exact hadamard_entry_sq hW (permDyadic L b q) idx

private lemma waveletLevel_twistSign_eq {L l : ℕ} (hLl : L ≤ l)
    {W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ} (hW : W.IsHadamard) (idx : Fin (2 ^ L))
    (b : SignSeq) (x : ℝ) :
    waveletLevel l (twistSign L W idx b) x =
      waveletLevel l b x * walshStretched L W idx (waveletPartial L b x) := by
  by_cases hex : ∃ m : Fin (2 ^ l), x ∈ dyadicU l m.val
  · rcases hex with ⟨m, hxm⟩
    let x₀ : ℝ := (m.val : ℝ) * (2 : ℝ) ^ (-(l : ℤ))
    have hx₀ : x₀ ∈ dyadicU l m.val := by
      rw [mem_dyadicU]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
      exact ⟨le_rfl, by linarith⟩
    have hconst : waveletPartial L b x = waveletPartial L b x₀ :=
      waveletPartial_const_on_dyadicU hLl b m.isLt hxm hx₀
    obtain ⟨hq_lt, hx₀L⟩ := mem_dyadicU_div_of_le hLl hx₀
    let q : Fin (2 ^ L) := ⟨m.val / 2 ^ (l - L), hq_lt⟩
    have hw_eq : walshStretched L W idx (waveletPartial L b x₀) = W (permDyadic L b q) idx :=
      walshStretched_waveletPartial_on_dyadicU L W b idx q hx₀L
    have hw_pm : walshStretched L W idx (waveletPartial L b x₀) = 1 ∨
        walshStretched L W idx (waveletPartial L b x₀) = -1 := by
      rw [hw_eq]
      exact hadamard_entry_eq_one_or_neg_one hW (permDyadic L b q) idx
    rw [waveletLevel_eq_single_on_dyadicU hxm, waveletLevel_eq_single_on_dyadicU hxm, hconst]
    have hnl : ¬ l < L := not_lt.mpr hLl
    rcases hw_pm with hw1 | hw1
    · have hsign : signVal (twistSign L W idx b l m) =
          signVal (b l m) * walshStretched L W idx (waveletPartial L b x₀) := by
        dsimp only [twistSign]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnl)]
        change signVal (if walshStretched L W idx (waveletPartial L b x₀) < 0 then
          !(b l m) else b l m) = _
        rw [hw1, ite_eq_right_iff.mpr (fun h ↦ by linarith)]
        ring
      rw [hsign]
      ring
    · have hsign : signVal (twistSign L W idx b l m) =
          signVal (b l m) * walshStretched L W idx (waveletPartial L b x₀) := by
        dsimp only [twistSign]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnl)]
        change signVal (if walshStretched L W idx (waveletPartial L b x₀) < 0 then
          !(b l m) else b l m) = _
        rw [hw1, ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (-1 : ℝ) < 0) h)]
        cases b l m <;> norm_num
      rw [hsign]
      ring
  · push Not at hex
    have h0 : ∀ b' : SignSeq, waveletLevel l b' x = 0 := fun b' ↦ by
      rw [waveletLevel_def]
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [haarChild_eq_zero_of_notMem (hex m), mul_zero]
    rw [h0, h0, zero_mul]

private lemma scale_sawtoothWalshCompLp_twistSign {M : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (idx : Fin (2 ^ targetLevel M)) (b : SignSeq) :
    let L := targetLevel M
    (((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ : ℝ) •
        sawtoothWalshCompLp L W idx (twistSign L W idx b) =
      radHaarLp b - radHaarPartialLp L b := by
  intro L
  rw [sawtoothWalshCompLp_eq_mul]
  apply Lp.ext
  have hsmul :
      ((((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ •
        sawtoothWalshMulLp L W idx (twistSign L W idx b) : Lp ℝ ⊤ unitMeasure) :
        ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ ((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ *
        sawtoothWalshMulLp L W idx (twistSign L W idx b) x :=
    Lp.coeFn_smul _ _
  have hsub :
      ((radHaarLp b - radHaarPartialLp L b : Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ radHaarLp b x - radHaarPartialLp L b x :=
    Lp.coeFn_sub _ _
  filter_upwards [hsmul, sawtoothWalshMulLp_ae_eq L W idx (twistSign L W idx b), hsub,
    radHaarLp_ae_eq b, radHaarPartialLp_ae_eq L b,
    walshStretched_waveletPartial_sq_ae_one hW idx b] with x hx1 hx2 hx3 hx4 hx5 hw2
  rw [hx1, hx2, hx3, hx4, hx5]
  have htail : waveletSeries (twistSign L W idx b) x -
      waveletPartial L (twistSign L W idx b) x =
      (waveletSeries b x - waveletPartial L b x) *
        walshStretched L W idx (waveletPartial L b x) := by
    rw [waveletSeries_sub_waveletPartial, waveletSeries_sub_waveletPartial, ← tsum_mul_right]
    refine tsum_congr fun r ↦ ?_
    exact waveletLevel_twistSign_eq (Nat.le_add_right L r) hW idx b x
  rw [htail, waveletPartial_twistSign_eq L W idx b le_rfl]
  have hne0 : (2 : ℝ) ^ L * Real.sqrt 3 ≠ 0 := by positivity
  calc ((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ *
        ((2 : ℝ) ^ L * Real.sqrt 3 *
          ((waveletSeries b x - waveletPartial L b x) *
            walshStretched L W idx (waveletPartial L b x)) *
          walshStretched L W idx (waveletPartial L b x))
      = (((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ * ((2 : ℝ) ^ L * Real.sqrt 3)) *
          (waveletSeries b x - waveletPartial L b x) *
          (walshStretched L W idx (waveletPartial L b x)) ^ 2 := by ring
    _ = 1 * (waveletSeries b x - waveletPartial L b x) * 1 := by rw [inv_mul_cancel₀ hne0, hw2]
    _ = waveletSeries b x - waveletPartial L b x := by ring

private def tailTestSeq (L L₁ : ℕ)
    (p : (l : Fin (L₁ + 1 - L)) → Fin (2 ^ (L + l.val)) → Bool) (tail : Bool) : SignSeq :=
  fun l m ↦
    if hlL : l < L then true
    else if hl₁ : l ≤ L₁ then
      p ⟨l - L, by omega⟩ ⟨m.val, by rw [Nat.add_sub_cancel' (not_lt.mp hlL)]; exact m.isLt⟩
    else tail

private lemma radHaarPartialLp_tailTestSeq (L L₁ : ℕ)
    (p : (l : Fin (L₁ + 1 - L)) → Fin (2 ^ (L + l.val)) → Bool) (tail : Bool) :
    radHaarPartialLp L (tailTestSeq L L₁ p tail) = radHaarPartialLp L (fun _ _ ↦ true) := by
  apply Lp.ext
  filter_upwards [radHaarPartialLp_ae_eq L (tailTestSeq L L₁ p tail),
    radHaarPartialLp_ae_eq L (fun _ _ ↦ true)] with x hx1 hx2
  rw [hx1, hx2]
  exact waveletPartial_congr (fun l hl _ ↦ by simp [tailTestSeq, hl]) x

private lemma sum_two_pow_Ico_add (L K : ℕ) :
    ∑ k ∈ Finset.range K, 2 ^ (L + k) = 2 ^ (L + K) - 2 ^ L := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, show L + (K + 1) = L + K + 1 by omega, pow_succ']
    have hle : 2 ^ L ≤ 2 ^ (L + K) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right L K)
    omega

private lemma dist_tailTestSeq_ge {L L₁ : ℕ} (hLL₁ : L ≤ L₁)
    {p₁ p₂ : (l : Fin (L₁ + 1 - L)) → Fin (2 ^ (L + l.val)) → Bool} {t₁ t₂ : Bool}
    (hne : (p₁, t₁) ≠ (p₂, t₂)) :
    (2 : ℝ) ^ (-(L₁ : ℤ)) ≤
      ‖radHaarLp (tailTestSeq L L₁ p₁ t₁) - radHaarLp (tailTestSeq L L₁ p₂ t₂)‖ := by
  classical
  by_cases hp : p₁ = p₂
  · subst hp
    have ht : t₁ ≠ t₂ := fun h ↦ hne (congrArg (Prod.mk p₁) h)
    have ht_not : t₂ = !t₁ := by cases t₁ <;> cases t₂ <;> simp_all
    let b₁ := tailTestSeq L L₁ p₁ t₁
    let b₂ := tailTestSeq L L₁ p₁ t₂
    have hdiff_eq : radHaarLp b₁ - radHaarLp b₂ =
        (2 : ℝ) • (radHaarLp b₁ - radHaarPartialLp (L₁ + 1) b₁) := by
      apply Lp.ext
      have h1 : ((radHaarLp b₁ - radHaarLp b₂ : Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure]
          fun x ↦ radHaarLp b₁ x - radHaarLp b₂ x := Lp.coeFn_sub _ _
      have h2 : (((2 : ℝ) • (radHaarLp b₁ - radHaarPartialLp (L₁ + 1) b₁) :
          Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure]
          fun x ↦ 2 * (radHaarLp b₁ - radHaarPartialLp (L₁ + 1) b₁) x := Lp.coeFn_smul _ _
      have h3 : ((radHaarLp b₁ - radHaarPartialLp (L₁ + 1) b₁ :
          Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure]
          fun x ↦ radHaarLp b₁ x - radHaarPartialLp (L₁ + 1) b₁ x := Lp.coeFn_sub _ _
      filter_upwards [h1, h2, h3, radHaarLp_ae_eq b₁, radHaarLp_ae_eq b₂,
        radHaarPartialLp_ae_eq (L₁ + 1) b₁] with x hx1 hx2 hx3 hxb1 hxb2 hxp1
      rw [hx1, hx2, hx3, hxb1, hxb2, hxp1]
      have hpart : waveletPartial (L₁ + 1) b₁ x = waveletPartial (L₁ + 1) b₂ x :=
        waveletPartial_congr (fun l hl _ ↦ by
          have hl₁ : l ≤ L₁ := Nat.lt_succ_iff.mp hl
          simp only [b₁, b₂, tailTestSeq]; split_ifs <;> rfl) x
      have htail : waveletSeries b₂ x - waveletPartial (L₁ + 1) b₂ x =
          -(waveletSeries b₁ x - waveletPartial (L₁ + 1) b₁ x) := by
        rw [waveletSeries_sub_waveletPartial, waveletSeries_sub_waveletPartial, ← tsum_neg]
        refine tsum_congr fun r ↦ ?_
        rw [waveletLevel_def, waveletLevel_def, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hnl : ¬ (L₁ + 1 + r < L) := by omega
        have hn1 : ¬ (L₁ + 1 + r ≤ L₁) := by omega
        have hb1_eq : b₁ (L₁ + 1 + r) m = t₁ := by simp [b₁, tailTestSeq, hnl, hn1]
        have hb2_eq : b₂ (L₁ + 1 + r) m = !t₁ := by simp [b₂, tailTestSeq, hnl, hn1, ht_not]
        rw [hb1_eq, hb2_eq]
        cases t₁ <;> simp
      have hid : waveletSeries b₁ x - waveletSeries b₂ x =
          (waveletSeries b₁ x - waveletPartial (L₁ + 1) b₁ x) -
            (waveletSeries b₂ x - waveletPartial (L₁ + 1) b₂ x) +
            (waveletPartial (L₁ + 1) b₁ x - waveletPartial (L₁ + 1) b₂ x) := by ring
      rw [hid, hpart, sub_self, add_zero, htail, hpart]
      ring
    have hsub_le := norm_restrictDyadic_le (L₀ := L₁ + 1) (j := 0) (by positivity)
      (radHaarLp b₁ - radHaarPartialLp (L₁ + 1) b₁)
    rw [restrictDyadic_sub,
      norm_restrictDyadic_radHaar_sub_partial (N := L₁ + 1) (j := 0)] at hsub_le
    rw [hdiff_eq, norm_smul, Real.norm_ofNat]
    have hpow : (2 : ℝ) ^ (-(L₁ : ℤ)) = 2 * (2 : ℝ) ^ (-((L₁ + 1 : ℕ) : ℤ)) := by
      rw [show (-((L₁ + 1 : ℕ) : ℤ)) = -1 + -(L₁ : ℤ) by push_cast; ring,
        zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    linarith
  · have hex : ∃ k : ℕ, ∃ hk : k < L₁ + 1 - L, p₁ ⟨k, hk⟩ ≠ p₂ ⟨k, hk⟩ := by
      by_contra h
      push Not at h
      exact hp (funext fun ⟨k, hk⟩ ↦ h k hk)
    set k₀ := Nat.find hex
    rcases Nat.find_spec hex with ⟨hk₀, hp_ne⟩
    have hm_ex : ∃ m : Fin (2 ^ (L + k₀)), p₁ ⟨k₀, hk₀⟩ m ≠ p₂ ⟨k₀, hk₀⟩ m := by
      by_contra h
      push Not at h
      exact hp_ne (funext h)
    rcases hm_ex with ⟨m_ex, hm_ex_ne⟩
    let l₀ : ℕ := L + k₀
    have hl₀_le : l₀ ≤ L₁ := by omega
    let b₁ := tailTestSeq L L₁ p₁ t₁
    let b₂ := tailTestSeq L L₁ p₂ t₂
    have hmin : ∀ l < l₀, ∀ x ∈ dyadicU 0 0,
        waveletPartial (l + 1) b₁ x = waveletPartial (l + 1) b₂ x := by
      intro l hl x _
      refine waveletPartial_congr (fun k hk _ ↦ ?_) x
      have hk_lt : k < l₀ := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hk) hl
      by_cases hkL : k < L
      · simp [b₁, b₂, tailTestSeq, hkL]
      · have hkl₁ : k ≤ L₁ := by omega
        have hksub : k - L < k₀ := by omega
        have hksub_lt : k - L < L₁ + 1 - L := by omega
        have heq_p : p₁ ⟨k - L, hksub_lt⟩ = p₂ ⟨k - L, hksub_lt⟩ :=
          not_not.mp fun hneq ↦ Nat.find_min hex hksub ⟨hksub_lt, hneq⟩
        simp [b₁, b₂, tailTestSeq, hkL, hkl₁, heq_p]
    let x₀ : ℝ := (m_ex.val : ℝ) * (2 : ℝ) ^ (-(l₀ : ℤ))
    have hx₀_m : x₀ ∈ dyadicU l₀ m_ex.val := by
      rw [mem_dyadicU]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(l₀ : ℤ)) := by positivity
      exact ⟨le_rfl, by linarith⟩
    have hx₀_U : x₀ ∈ dyadicU 0 0 := by
      rw [dyadicU_zero_zero]
      exact dyadicU_subset_Ico m_ex.isLt hx₀_m
    have hdiff : ∃ x ∈ dyadicU 0 0,
        waveletPartial (l₀ + 1) b₁ x ≠ waveletPartial (l₀ + 1) b₂ x := by
      refine ⟨x₀, hx₀_U, ?_⟩
      have hprev : waveletPartial l₀ b₁ x₀ = waveletPartial l₀ b₂ x₀ := by
        rcases Nat.eq_zero_or_pos l₀ with hl0 | hl0
        · rw [hl0]; simp
        · have hsub1 := hmin (l₀ - 1) (Nat.sub_lt hl0 Nat.zero_lt_one) x₀ hx₀_U
          rwa [Nat.sub_add_cancel hl0] at hsub1
      rw [waveletPartial_succ, waveletPartial_succ, hprev]
      intro heq
      have hlev := add_left_cancel heq
      rw [waveletLevel_eq_single_on_dyadicU hx₀_m,
        waveletLevel_eq_single_on_dyadicU hx₀_m] at hlev
      have hhaar_ne : haarChild l₀ m_ex.val x₀ ≠ 0 := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((l₀ : ℤ) + 1)) := by positivity
        have hx₀_l : x₀ ∈ dyadicU (l₀ + 1) (2 * m_ex.val) := by
          rw [mem_dyadicU]
          have hpow : (2 : ℝ) ^ (-((l₀ + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(l₀ : ℤ)) / 2 := by
            push_cast; rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one, div_eq_mul_inv]
          rw [hpow]
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(l₀ : ℤ)) := by positivity
          push_cast
          constructor <;> dsimp [x₀] <;> linarith
        rw [haarChild_on_left hx₀_l]
        exact hpos.ne'
      have hsign := mul_right_cancel₀ hhaar_ne hlev
      have hbeq : b₁ l₀ m_ex = b₂ l₀ m_ex := by
        cases h1 : b₁ l₀ m_ex <;> cases h2 : b₂ l₀ m_ex
        · rfl
        · rw [h1, h2] at hsign; norm_num at hsign
        · rw [h1, h2] at hsign; norm_num at hsign
        · rfl
      have hnl : ¬ l₀ < L := by omega
      have hsub : l₀ - L = k₀ := by omega
      simp only [b₁, b₂, tailTestSeq, hnl, ↓reduceDIte, hl₀_le] at hbeq
      have hcongr : ∀ (q : Fin (L₁ + 1 - L)) (hq : q.val = k₀)
          (x : Fin (2 ^ (L + q.val))) (hx : x.val = m_ex.val),
          p₁ q x = p₂ q x → p₁ ⟨k₀, hk₀⟩ m_ex = p₂ ⟨k₀, hk₀⟩ m_ex := by
        intro q hq x hx hpx
        have hq' : q = ⟨k₀, hk₀⟩ := Fin.ext hq
        have hx' : x = Fin.cast (by rw [hq]) m_ex := Fin.ext (by simpa using hx)
        rw [hx'] at hpx
        subst hq'
        simpa using hpx
      exact hm_ex_ne (hcongr ⟨l₀ - L, by omega⟩ hsub
        ⟨m_ex.val, by rw [Nat.add_sub_cancel' (not_lt.mp hnl)]; exact m_ex.isLt⟩ rfl hbeq)
    have hlow := wavelet_distance_lower_of_level (L₀ := 0) (j := 0) (by norm_num) b₁ b₂ hmin hdiff
    rw [← restrictDyadic_zero_zero (radHaarLp b₁ - radHaarLp b₂), restrictDyadic_sub]
    have hexp : (2 : ℝ) ^ (-(L₁ : ℤ)) ≤ (2 : ℝ) ^ (-max (l₀ : ℤ) ((0 : ℤ) - 1)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact hexp.trans hlow

/-- Separate approximation lower bound (`thm:wavelet_separated`). -/
theorem wavelet_separated {M : ℕ} (hM : 0 < M) (n : Fin M → ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) :
    let L := targetLevel M
    let F := orthTargetClass M W hW
    let nMin := Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
    Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - (Nat.clog 2 (nMin + 2 ^ L) : ℤ)) ≤
        sepMinimaxDistortion M F n ∧
      ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((nMin : ℝ) + (2 : ℝ) ^ L) ≤
        Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - (Nat.clog 2 (nMin + 2 ^ L) : ℤ)) := by
  have : NeZero M := ⟨hM.ne'⟩
  intro L F nMin
  have hneF : F.Nonempty := orthTargetClass_nonempty M W hW
  have hbddF : BddAbove (Set.range fun h : F ↦ ‖(h : Lp (Fin M → ℝ) ⊤ unitMeasure)‖) :=
    bddAbove_norm_orthTargetClass M W hW
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
  have hi₀' : n i₀ = nMin := hi₀.symm
  have hsep_ge : minimaxDistortion (Lp ℝ ⊤ unitMeasure) (marginalSet F i₀) nMin ≤
      sepMinimaxDistortion M F n := by
    rw [sepMinimaxDistortion_eq_iSup hneF hbddF, ← hi₀']
    exact le_ciSup (f := fun j : Fin M ↦
      minimaxDistortion (Lp ℝ ⊤ unitMeasure) (marginalSet F j) (n j))
      (Finite.bddAbove_range _) i₀
  have hpart1 : Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - (Nat.clog 2 (nMin + 2 ^ L) : ℤ)) ≤
      minimaxDistortion (Lp ℝ ⊤ unitMeasure) (marginalSet F i₀) nMin := by
    rw [minimaxDistortion_def]
    have : Nonempty (Codec (Lp ℝ ⊤ unitMeasure) (marginalSet F i₀) nMin) :=
      ⟨⟨fun _ _ ↦ false, fun _ ↦ 0⟩⟩
    refine le_ciInf fun c ↦ ?_
    have hne_marg : (marginalSet F i₀).Nonempty :=
      let ⟨h, hh⟩ := hneF; ⟨coordLp h i₀, mem_marginalSet hh i₀⟩
    refine le_trans ?_ (c.worstDistortion_ge_projError hne_marg)
    set idx₀ : Fin (2 ^ L) := Fin.castLE (le_two_pow_targetLevel M) i₀
    set C₀ : Set (Lp ℝ ⊤ unitMeasure) := Set.range c.decode
    have hC₀fin : C₀.Finite := finite_range_decode c
    have hC₀ne : C₀.Nonempty := nonempty_range_decode c
    have hC₀card : C₀.ncard ≤ 2 ^ nMin := ncard_range_decode_le c
    have hbdd_marg : BddAbove (Set.range fun g : marginalSet F i₀ ↦
        ‖(g : Lp ℝ ⊤ unitMeasure) - projDiscretization C₀ g‖) := by
      have hbdd_j : BddAbove (Set.range fun g : marginalSet F i₀ ↦
          ‖(g : Lp ℝ ⊤ unitMeasure)‖) := by
        refine ⟨Real.sqrt 3, ?_⟩
        rintro _ ⟨⟨g, h, hh, rfl⟩, rfl⟩
        rcases hh with ⟨b, rfl⟩
        exact (norm_coordLp_le _ i₀).trans (norm_orthTargetElem_le W hW b)
      rcases hbdd_j with ⟨R, hR⟩
      rcases hC₀ne with ⟨y₀, hy₀⟩
      refine ⟨R + ‖y₀‖, ?_⟩
      rintro _ ⟨g, rfl⟩
      have hg : ‖(g : Lp ℝ ⊤ unitMeasure)‖ ≤ R := hR ⟨g, rfl⟩
      linarith [norm_sub_projDiscretization_le hC₀fin ⟨y₀, hy₀⟩ g.1 hy₀, norm_sub_le g.1 y₀]
    have hscale_bound : ∀ b : SignSeq,
        (∀ l < L, ∀ m, b l m = true) →
        let s : ℝ := ((2 : ℝ) ^ L * Real.sqrt 3)⁻¹
        let C : Set (Lp ℝ ⊤ unitMeasure) := (fun y ↦ s • y) '' C₀
        ‖(radHaarLp b - radHaarPartialLp L (fun _ _ ↦ true)) -
            projDiscretization C (radHaarLp b - radHaarPartialLp L (fun _ _ ↦ true))‖ ≤
          s * projError (marginalSet F i₀) C₀ := by
      intro b hb s C
      have hpart_eq : radHaarPartialLp L b = radHaarPartialLp L (fun _ _ ↦ true) := by
        apply Lp.ext
        filter_upwards [radHaarPartialLp_ae_eq L b,
          radHaarPartialLp_ae_eq L (fun _ _ ↦ true)] with x hx1 hx2
        rw [hx1, hx2]
        exact waveletPartial_congr (fun l hl _ ↦ hb l hl _) x
      let b' := twistSign L W idx₀ b
      let yb : Lp ℝ ⊤ unitMeasure := coordLp (orthTargetElem M W hW b') i₀
      have hyb : yb ∈ marginalSet F i₀ :=
        mem_marginalSet (h := orthTargetElem M W hW b')
          (⟨b', rfl⟩ : orthTargetElem M W hW b' ∈ F) i₀
      have hyb_eq : s • yb = radHaarLp b - radHaarPartialLp L (fun _ _ ↦ true) := by
        dsimp only [yb, b', s]
        rw [coordLp_orthTargetElem, ← hpart_eq]
        exact scale_sawtoothWalshCompLp_twistSign W hW idx₀ b
      let z₀ := projDiscretization C₀ yb
      have hz₀ : z₀ ∈ C₀ := projDiscretization_mem hC₀fin hC₀ne yb
      have hz₀_C : s • z₀ ∈ C := ⟨z₀, hz₀, rfl⟩
      have hCfin : C.Finite := hC₀fin.image _
      have hCne : C.Nonempty := ⟨s • z₀, hz₀_C⟩
      have hproj := norm_sub_projDiscretization_le hCfin hCne
        (radHaarLp b - radHaarPartialLp L (fun _ _ ↦ true)) hz₀_C
      have hs_nonneg : 0 ≤ s := by dsimp [s]; positivity
      have hnorm_eq : ‖(radHaarLp b - radHaarPartialLp L (fun _ _ ↦ true)) - s • z₀‖ =
          s * ‖yb - z₀‖ := by
        rw [← hyb_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg hs_nonneg]
      have hle_err : ‖yb - z₀‖ ≤ projError (marginalSet F i₀) C₀ :=
        le_ciSup hbdd_marg ⟨yb, hyb⟩
      exact hproj.trans (hnorm_eq ▸ mul_le_mul_of_nonneg_left hle_err hs_nonneg)
    by_cases hn0 : nMin = 0
    · have hclog0 : Nat.clog 2 (nMin + 2 ^ L) = L := by
        rw [hn0, zero_add]
        exact Nat.clog_pow 2 L (by norm_num)
      rw [hclog0, sub_self, zpow_zero, mul_one]
      let s : ℝ := ((2 : ℝ) ^ L * Real.sqrt 3)⁻¹
      let C : Set (Lp ℝ ⊤ unitMeasure) := (fun y ↦ s • y) '' C₀
      have hCfin : C.Finite := hC₀fin.image _
      have hCne : C.Nonempty := hC₀ne.image _
      have hCcard : C.ncard ≤ 1 := by
        have hle1 : C.ncard ≤ C₀.ncard := Set.ncard_image_le hC₀fin
        have hle2 : C₀.ncard ≤ 1 := by simpa [hn0] using hC₀card
        exact hle1.trans hle2
      let bPos : SignSeq := fun _ _ ↦ true
      let bNeg : SignSeq := fun l _ ↦ decide (l < L)
      have hbPos : ∀ l < L, ∀ m, bPos l m = true := fun _ _ _ ↦ rfl
      have hbNeg : ∀ l < L, ∀ m, bNeg l m = true := fun l hl _ ↦ decide_eq_true hl
      have hp1 := hscale_bound bPos hbPos
      have hp2 := hscale_bound bNeg hbNeg
      set gPos := radHaarLp bPos - radHaarPartialLp L (fun _ _ ↦ true)
      set gNeg := radHaarLp bNeg - radHaarPartialLp L (fun _ _ ↦ true)
      have hsame : projDiscretization C gPos = projDiscretization C gNeg := by
        rcases hCne with ⟨y₀, hy₀⟩
        have hmem1 := projDiscretization_mem hCfin ⟨y₀, hy₀⟩ gPos
        have hmem2 := projDiscretization_mem hCfin ⟨y₀, hy₀⟩ gNeg
        exact (Set.ncard_le_one hCfin).mp hCcard _ hmem1 _ hmem2
      have hdist_lo : 2 * (2 : ℝ) ^ (-(L : ℤ)) ≤ ‖gPos - gNeg‖ := by
        have hdiff : gPos - gNeg = (2 : ℝ) • (radHaarLp bPos - radHaarPartialLp L bPos) := by
          apply Lp.ext
          have h1 : ((gPos - gNeg : Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure]
              fun x ↦ gPos x - gNeg x := Lp.coeFn_sub _ _
          have h2 : (((2 : ℝ) • (radHaarLp bPos - radHaarPartialLp L bPos) :
              Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure]
              fun x ↦ 2 * (radHaarLp bPos - radHaarPartialLp L bPos) x := Lp.coeFn_smul _ _
          have h3 : ((radHaarLp bPos - radHaarPartialLp L bPos :
              Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure]
              fun x ↦ radHaarLp bPos x - radHaarPartialLp L bPos x := Lp.coeFn_sub _ _
          have hg2 : (gNeg : ℝ → ℝ) =ᵐ[unitMeasure]
              fun x ↦ radHaarLp bNeg x - radHaarPartialLp L bPos x := Lp.coeFn_sub _ _
          filter_upwards [h1, h2, h3, hg2, radHaarLp_ae_eq bPos, radHaarLp_ae_eq bNeg,
            radHaarPartialLp_ae_eq L bPos] with x hx1 hx2 hx3 hxg2 hxp hxn hxpart
          rw [hx1, hx2, hx3, hxg2, hxp, hxn, hxpart]
          have hpart_eq : waveletPartial L bPos x = waveletPartial L bNeg x :=
            waveletPartial_congr (fun l hl _ ↦ by simp [bPos, bNeg, hl]) x
          have htail : waveletSeries bNeg x - waveletPartial L bNeg x =
              -(waveletSeries bPos x - waveletPartial L bPos x) := by
            rw [waveletSeries_sub_waveletPartial, waveletSeries_sub_waveletPartial, ← tsum_neg]
            refine tsum_congr fun r ↦ ?_
            rw [waveletLevel_def, waveletLevel_def, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have h1' : bPos (L + r) m = true := rfl
            have h2' : bNeg (L + r) m = false := decide_eq_false (by omega)
            rw [h1', h2', signVal_true, signVal_false]
            ring
          have hid : waveletSeries bPos x - waveletSeries bNeg x =
              (waveletSeries bPos x - waveletPartial L bPos x) -
                (waveletSeries bNeg x - waveletPartial L bNeg x) +
                (waveletPartial L bPos x - waveletPartial L bNeg x) := by ring
          have hsub_g : (waveletSeries bPos x - waveletPartial L bPos x) -
              (waveletSeries bNeg x - waveletPartial L bPos x) =
              waveletSeries bPos x - waveletSeries bNeg x := by ring
          rw [hsub_g, hid, hpart_eq, sub_self, add_zero, htail, hpart_eq]
          ring
        have hsub_le := norm_restrictDyadic_le (L₀ := L) (j := 0) (by positivity)
          (radHaarLp bPos - radHaarPartialLp L bPos)
        rw [restrictDyadic_sub,
          norm_restrictDyadic_radHaar_sub_partial (N := L) (j := 0)] at hsub_le
        rw [hdiff, norm_smul, Real.norm_ofNat]
        linarith
      have htri : ‖gPos - gNeg‖ ≤
          ‖gPos - projDiscretization C gPos‖ + ‖gNeg - projDiscretization C gNeg‖ := by
        have hid : gPos - gNeg =
            (gPos - projDiscretization C gPos) - (gNeg - projDiscretization C gNeg) := by
          rw [hsame]; abel
        rw [hid]
        exact norm_sub_le _ _
      have h2le : 2 * (2 : ℝ) ^ (-(L : ℤ)) ≤ 2 * (s * projError (marginalSet F i₀) C₀) := by
        linarith
      have h1le : (2 : ℝ) ^ (-(L : ℤ)) ≤ s * projError (marginalSet F i₀) C₀ := by linarith
      have hpos_den : (0 : ℝ) < (2 : ℝ) ^ L * Real.sqrt 3 := by positivity
      have hs_eq : s = ((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ := rfl
      rw [hs_eq, ← div_eq_inv_mul, le_div_iff₀ hpos_den] at h1le
      have hpow : (2 : ℝ) ^ (-(L : ℤ)) * ((2 : ℝ) ^ L * Real.sqrt 3) = Real.sqrt 3 := by
        rw [← zpow_natCast (2 : ℝ) L]
        calc (2 : ℝ) ^ (-(L : ℤ)) * ((2 : ℝ) ^ (L : ℤ) * Real.sqrt 3)
            = ((2 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ (L : ℤ)) * Real.sqrt 3 := by ring
          _ = 1 * Real.sqrt 3 := by
              rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
          _ = Real.sqrt 3 := one_mul _
      linarith
    · have hn_pos : 0 < nMin := Nat.pos_of_ne_zero hn0
      have h2L_lt : 2 ^ L < nMin + 2 ^ L := by omega
      have hL_lt_clog : L < Nat.clog 2 (nMin + 2 ^ L) :=
        (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr h2L_lt
      set L₁ := Nat.clog 2 (nMin + 2 ^ L) - 1
      have hLL₁ : L ≤ L₁ := by omega
      have hL₁_succ : L₁ + 1 = Nat.clog 2 (nMin + 2 ^ L) := by omega
      have hn_le_pow : nMin ≤ 2 ^ (L₁ + 1) - 2 ^ L := by
        have hclog_le := Nat.le_pow_clog (by norm_num : 1 < 2) (nMin + 2 ^ L)
        rw [← hL₁_succ] at hclog_le
        omega
      let MidPrefix := (l : Fin (L₁ + 1 - L)) → Fin (2 ^ (L + l.val)) → Bool
      let s : ℝ := ((2 : ℝ) ^ L * Real.sqrt 3)⁻¹
      let C : Set (Lp ℝ ⊤ unitMeasure) := (fun y ↦ s • y) '' C₀
      have hCfin : C.Finite := hC₀fin.image _
      have hCne : C.Nonempty := hC₀ne.image _
      have hCcard : C.ncard ≤ 2 ^ nMin := (Set.ncard_image_le hC₀fin).trans hC₀card
      let φ : MidPrefix × Bool → hCfin.toFinset := fun x ↦
        ⟨projDiscretization C (radHaarLp (tailTestSeq L L₁ x.1 x.2) -
            radHaarPartialLp L (fun _ _ ↦ true)),
          hCfin.mem_toFinset.mpr (projDiscretization_mem hCfin hCne _)⟩
      have hcard_prod : C.ncard < Fintype.card (MidPrefix × Bool) := by
        have hcard_mid : Fintype.card MidPrefix = 2 ^ (2 ^ (L₁ + 1) - 2 ^ L) := by
          calc Fintype.card MidPrefix
              = ∏ l : Fin (L₁ + 1 - L), Fintype.card (Fin (2 ^ (L + l.val)) → Bool) :=
                Fintype.card_pi
            _ = ∏ l : Fin (L₁ + 1 - L), 2 ^ (2 ^ (L + l.val)) :=
                Finset.prod_congr rfl fun l _ ↦ by simp
            _ = 2 ^ (∑ l : Fin (L₁ + 1 - L), 2 ^ (L + l.val)) := Finset.prod_pow_eq_pow_sum _ _ _
            _ = 2 ^ (∑ k ∈ Finset.range (L₁ + 1 - L), 2 ^ (L + k)) := by
                congr 1; exact Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ (L + k)) (L₁ + 1 - L)
            _ = 2 ^ (2 ^ (L + (L₁ + 1 - L)) - 2 ^ L) := by rw [sum_two_pow_Ico_add]
            _ = 2 ^ (2 ^ (L₁ + 1) - 2 ^ L) := by
                rw [show L + (L₁ + 1 - L) = L₁ + 1 by omega]
        rw [Fintype.card_prod, Fintype.card_bool, hcard_mid]
        have hpow_le : 2 ^ nMin ≤ 2 ^ (2 ^ (L₁ + 1) - 2 ^ L) :=
          Nat.pow_le_pow_right (by norm_num) hn_le_pow
        have hpos_pow : 0 < 2 ^ (2 ^ (L₁ + 1) - 2 ^ L) := by positivity
        omega
      have hnot_inj : ¬ Function.Injective φ := by
        intro hinj
        have hle_card : Fintype.card (MidPrefix × Bool) ≤ Fintype.card hCfin.toFinset :=
          Fintype.card_le_of_injective φ hinj
        have hcardC : Fintype.card hCfin.toFinset = C.ncard := by
          rw [Fintype.card_coe, Set.ncard_eq_toFinset_card C hCfin]
        omega
      rw [Function.Injective] at hnot_inj
      push Not at hnot_inj
      rcases hnot_inj with ⟨⟨p₁, t₁⟩, ⟨p₂, t₂⟩, hφ, hne⟩
      have hsame : projDiscretization C (radHaarLp (tailTestSeq L L₁ p₁ t₁) -
            radHaarPartialLp L (fun _ _ ↦ true)) =
          projDiscretization C (radHaarLp (tailTestSeq L L₁ p₂ t₂) -
            radHaarPartialLp L (fun _ _ ↦ true)) :=
        congrArg Subtype.val hφ
      have hdist := dist_tailTestSeq_ge hLL₁ hne
      have hp1 := hscale_bound (tailTestSeq L L₁ p₁ t₁)
        (fun l hl _ ↦ by simp [tailTestSeq, hl])
      have hp2 := hscale_bound (tailTestSeq L L₁ p₂ t₂)
        (fun l hl _ ↦ by simp [tailTestSeq, hl])
      have htri : ‖radHaarLp (tailTestSeq L L₁ p₁ t₁) - radHaarLp (tailTestSeq L L₁ p₂ t₂)‖ ≤
          2 * (s * projError (marginalSet F i₀) C₀) := by
        have hid : radHaarLp (tailTestSeq L L₁ p₁ t₁) - radHaarLp (tailTestSeq L L₁ p₂ t₂) =
            ((radHaarLp (tailTestSeq L L₁ p₁ t₁) - radHaarPartialLp L (fun _ _ ↦ true)) -
              projDiscretization C (radHaarLp (tailTestSeq L L₁ p₁ t₁) -
                radHaarPartialLp L (fun _ _ ↦ true))) -
            ((radHaarLp (tailTestSeq L L₁ p₂ t₂) - radHaarPartialLp L (fun _ _ ↦ true)) -
              projDiscretization C (radHaarLp (tailTestSeq L L₁ p₂ t₂) -
                radHaarPartialLp L (fun _ _ ↦ true))) := by
          rw [hsame]; abel
        rw [hid]
        exact (norm_sub_le _ _).trans (by linarith)
      have hle_div : (2 : ℝ) ^ (-((L₁ + 1 : ℕ) : ℤ)) ≤ s * projError (marginalSet F i₀) C₀ := by
        have hpow2 : (2 : ℝ) ^ (-(L₁ : ℤ)) = 2 * (2 : ℝ) ^ (-((L₁ + 1 : ℕ) : ℤ)) := by
          rw [show (-((L₁ + 1 : ℕ) : ℤ)) = -1 + -(L₁ : ℤ) by push_cast; ring,
            zpow_add₀ (by norm_num), zpow_neg_one]
          ring
        linarith
      have hpos_den : (0 : ℝ) < (2 : ℝ) ^ L * Real.sqrt 3 := by positivity
      have hs_eq : s = ((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ := rfl
      rw [hs_eq, ← div_eq_inv_mul, le_div_iff₀ hpos_den] at hle_div
      have hpow_final : (2 : ℝ) ^ (-((L₁ + 1 : ℕ) : ℤ)) * ((2 : ℝ) ^ L * Real.sqrt 3) =
          Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - (Nat.clog 2 (nMin + 2 ^ L) : ℤ)) := by
        rw [← hL₁_succ, ← zpow_natCast (2 : ℝ) L]
        calc (2 : ℝ) ^ (-((L₁ + 1 : ℕ) : ℤ)) * ((2 : ℝ) ^ (L : ℤ) * Real.sqrt 3)
            = Real.sqrt 3 * ((2 : ℝ) ^ (L : ℤ) * (2 : ℝ) ^ (-((L₁ + 1 : ℕ) : ℤ))) := by ring
          _ = Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - ((L₁ + 1 : ℕ) : ℤ)) := by
              rw [← zpow_add₀ (by norm_num), sub_eq_add_neg]
      linarith
  refine ⟨hpart1.trans hsep_ge, ?_⟩
  have hk_lt : (2 ^ Nat.clog 2 (nMin + 2 ^ L) : ℝ) < 2 * ((nMin : ℝ) + (2 : ℝ) ^ L) := by
    have hpos_sum : 0 < nMin + 2 ^ L := by positivity
    exact_mod_cast two_pow_targetLevel_lt_two_mul hpos_sum
  have hden_pos : (0 : ℝ) < (nMin : ℝ) + (2 : ℝ) ^ L := by positivity
  have hinv : (2 * ((nMin : ℝ) + (2 : ℝ) ^ L))⁻¹ ≤
      (2 ^ Nat.clog 2 (nMin + 2 ^ L) : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) hk_lt.le
  have hmul := mul_le_mul_of_nonneg_left hinv
    (by positivity : 0 ≤ (2 : ℝ) ^ (L : ℤ) * Real.sqrt 3)
  have hlhs : ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((nMin : ℝ) + (2 : ℝ) ^ L) =
      ((2 : ℝ) ^ (L : ℤ) * Real.sqrt 3) * (2 * ((nMin : ℝ) + (2 : ℝ) ^ L))⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]
    field_simp
  have hrhs : Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - (Nat.clog 2 (nMin + 2 ^ L) : ℤ)) =
      ((2 : ℝ) ^ (L : ℤ) * Real.sqrt 3) * (2 ^ Nat.clog 2 (nMin + 2 ^ L) : ℝ)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast]
    norm_cast
    field_simp
  linarith

/-! ### 3. Joint Approximation Upper Bound (`thm:wavelet_joint`) -/

private def truncSign (K : ℕ) (p : (l : Fin K) → Fin (2 ^ l.val) → Bool) : SignSeq :=
  fun l m ↦ if h : l < K then p ⟨l, h⟩ m else true

private lemma memLp_jointTruncCoord {L : ℕ} (K : ℕ)
    {W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ} (hW : W.IsHadamard)
    (idx : Fin (2 ^ L)) (b : SignSeq) :
    MemLp (fun x ↦ (2 : ℝ) ^ L * Real.sqrt 3 *
      (waveletPartial K b x - waveletPartial L b x) *
      walshStretched L W idx (waveletPartial L b x)) ⊤ unitMeasure := by
  have hm : Measurable (fun x ↦ (2 : ℝ) ^ L * Real.sqrt 3 *
      (waveletPartial K b x - waveletPartial L b x) *
      walshStretched L W idx (waveletPartial L b x)) :=
    (measurable_const.mul ((measurable_waveletPartial K b).sub (measurable_waveletPartial L b))).mul
      ((measurable_walshStretched W idx).comp (measurable_waveletPartial L b))
  refine memLp_top_of_bound hm.aestronglyMeasurable ((2 : ℝ) ^ L * Real.sqrt 3 * 2)
    (ae_of_all _ fun x ↦ ?_)
  have hdiff : |waveletPartial K b x - waveletPartial L b x| ≤ 2 := by
    have h1 := abs_waveletSeries_sub_waveletPartial_le K b x
    have h2 := abs_waveletSeries_sub_waveletPartial_le L b x
    have hK1 : (2 : ℝ) ^ (-(K : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hL1 : (2 : ℝ) ^ (-(L : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have htri : |waveletPartial K b x - waveletPartial L b x| ≤
        |waveletSeries b x - waveletPartial L b x| +
          |waveletSeries b x - waveletPartial K b x| := by
      rw [show waveletPartial K b x - waveletPartial L b x =
        (waveletSeries b x - waveletPartial L b x) -
          (waveletSeries b x - waveletPartial K b x) by ring]
      exact abs_sub _ _
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ L * Real.sqrt 3)]
  have hw := abs_walshStretched_le_one hW idx (waveletPartial L b x)
  calc (2 : ℝ) ^ L * Real.sqrt 3 * |waveletPartial K b x - waveletPartial L b x| *
        |walshStretched L W idx (waveletPartial L b x)|
      ≤ (2 : ℝ) ^ L * Real.sqrt 3 * 2 * 1 := by
        refine mul_le_mul ?_ hw (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = (2 : ℝ) ^ L * Real.sqrt 3 * 2 := mul_one _

/-- Truncated joint reconstruction element built from the first `K` levels of a sign sequence. -/
noncomputable def jointTruncElem (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (K : ℕ)
    (p : (l : Fin K) → Fin (2 ^ l.val) → Bool) : Lp (Fin M → ℝ) ⊤ unitMeasure :=
  vecOfCoords fun j ↦
    let idx : Fin (2 ^ targetLevel M) := Fin.castLE (le_two_pow_targetLevel M) j
    (memLp_jointTruncCoord K hW idx (truncSign K p)).toLp _

lemma norm_orthTargetElem_sub_jointTruncElem_le {M : ℕ} (hM : 0 < M)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (K : ℕ) (hLK : targetLevel M ≤ K) (b : SignSeq) :
    let L := targetLevel M
    let p : (l : Fin K) → Fin (2 ^ l.val) → Bool := fun l m ↦ b l.val m
    ‖orthTargetElem M W hW b - jointTruncElem M W hW K p‖ ≤
      (2 : ℝ) ^ (L : ℤ) * Real.sqrt 3 * (2 : ℝ) ^ (-(K : ℤ)) := by
  have : NeZero M := ⟨hM.ne'⟩
  intro L p
  rw [norm_lp_pi_eq_sup]
  refine ciSup_le fun j ↦ ?_
  rw [coordLp_sub, coordLp_orthTargetElem, jointTruncElem, coordLp_vecOfCoords]
  set idx : Fin (2 ^ L) := Fin.castLE (le_two_pow_targetLevel M) j
  have hsub_ae : ((sawtoothWalshCompLp L W idx b -
      (memLp_jointTruncCoord K hW idx (truncSign K p)).toLp _ :
      Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ sawtoothWalshCompLp L W idx b x -
        ((memLp_jointTruncCoord K hW idx (truncSign K p)).toLp _) x :=
    Lp.coeFn_sub _ _
  refine norm_lp_top_le_of_ae_bound _ (by positivity) ?_
  filter_upwards [hsub_ae, sawtoothWalshCompLp_ae_eq L W idx b,
    sawtoothWalsh_comp_ae_eq L W idx b,
    MemLp.coeFn_toLp (memLp_jointTruncCoord K hW idx (truncSign K p))] with
    x hxs hcomp hmul htr
  rw [hxs, hcomp, hmul, htr, Real.norm_eq_abs]
  have hpartK : waveletPartial K (truncSign K p) x = waveletPartial K b x :=
    waveletPartial_congr (fun l hl _ ↦ by simp [truncSign, hl, p]) x
  have hpartL : waveletPartial L (truncSign K p) x = waveletPartial L b x :=
    waveletPartial_congr (fun l hl _ ↦ by simp [truncSign, hl.trans_le hLK, p]) x
  rw [hpartK, hpartL]
  have hid : (2 : ℝ) ^ L * Real.sqrt 3 * (waveletSeries b x - waveletPartial L b x) *
        walshStretched L W idx (waveletPartial L b x) -
      (2 : ℝ) ^ L * Real.sqrt 3 * (waveletPartial K b x - waveletPartial L b x) *
        walshStretched L W idx (waveletPartial L b x) =
      (2 : ℝ) ^ (L : ℤ) * Real.sqrt 3 * (waveletSeries b x - waveletPartial K b x) *
        walshStretched L W idx (waveletPartial L b x) := by
    rw [zpow_natCast]
    ring
  rw [hid, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (L : ℤ) * Real.sqrt 3)]
  have htail := abs_waveletSeries_sub_waveletPartial_le K b x
  have hw := abs_walshStretched_le_one hW idx (waveletPartial L b x)
  calc (2 : ℝ) ^ (L : ℤ) * Real.sqrt 3 * |waveletSeries b x - waveletPartial K b x| *
        |walshStretched L W idx (waveletPartial L b x)|
      ≤ (2 : ℝ) ^ (L : ℤ) * Real.sqrt 3 * (2 : ℝ) ^ (-(K : ℤ)) * 1 := by
        refine mul_le_mul ?_ hw (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (2 : ℝ) ^ (L : ℤ) * Real.sqrt 3 * (2 : ℝ) ^ (-(K : ℤ)) := mul_one _

private lemma sum_two_pow_range (K : ℕ) :
    ∑ l ∈ Finset.range K, 2 ^ l = 2 ^ K - 1 := by
  simpa using sum_two_pow_Ico_add 0 K

private noncomputable def jointTruncEmbed (K N : ℕ) (hK : 2 ^ K - 1 ≤ N) :
    ((l : Fin K) → Fin (2 ^ l.val) → Bool) → (Fin N → Bool) := by
  classical
  let P := (l : Fin K) → Fin (2 ^ l.val) → Bool
  have hcardP : Fintype.card P ≤ 2 ^ N := by
    calc Fintype.card P
        = ∏ l : Fin K, Fintype.card (Fin (2 ^ l.val) → Bool) := Fintype.card_pi
      _ = ∏ l : Fin K, 2 ^ (2 ^ l.val) := Finset.prod_congr rfl fun l _ ↦ by simp
      _ = 2 ^ (∑ l : Fin K, 2 ^ l.val) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 2 ^ (∑ l ∈ Finset.range K, 2 ^ l) := by
          congr 1; exact Fin.sum_univ_eq_sum_range (fun l ↦ 2 ^ l) K
      _ = 2 ^ (2 ^ K - 1) := by rw [sum_two_pow_range K]
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hK
  let eP : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let eN : (Fin N → Bool) ≃ Fin (2 ^ N) := Fintype.equivFinOfCardEq (by simp)
  exact fun p ↦ eN.symm (Fin.castLE hcardP (eP p))

private lemma jointTruncEmbed_injective (K N : ℕ) (hK : 2 ^ K - 1 ≤ N) :
    Function.Injective (jointTruncEmbed K N hK) := by
  classical
  dsimp only [jointTruncEmbed]
  intro p₁ p₂ h
  have h1 := (Fintype.equivFinOfCardEq (α := Fin N → Bool) (by simp)).symm.injective h
  have h2 := Fin.castLE_injective _ h1
  exact (Fintype.equivFin ((l : Fin K) → Fin (2 ^ l.val) → Bool)).injective h2

/-- Explicit `N`-bit joint truncation codec encoding the first `K = Nat.log 2 (N + 1)` levels. -/
noncomputable def jointTruncationCodec {M N : ℕ} (_hN : 2 ^ targetLevel M ≤ N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) : JointCodec M (orthTargetClass M W hW) N := by
  classical
  let K := Nat.log 2 (N + 1)
  have hKcard : 2 ^ K - 1 ≤ N := by
    have hle : 2 ^ K ≤ N + 1 := Nat.pow_log_le_self 2 (by omega)
    omega
  exact
    { encode := fun h ↦
        let b := Classical.choose (h.2 : ∃ b : SignSeq, orthTargetElem M W hW b = h.1)
        jointTruncEmbed K N hKcard (fun l m ↦ b l.val m)
      decode := fun bits ↦
        if hex : ∃ p : (l : Fin K) → Fin (2 ^ l.val) → Bool,
            jointTruncEmbed K N hKcard p = bits then
          jointTruncElem M W hW K (Classical.choose hex)
        else 0 }

lemma jointTruncationCodec_worstDistortion_le {M N : ℕ} (hM : 0 < M)
    (hN : 2 ^ targetLevel M ≤ N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) :
    (jointTruncationCodec hN W hW).worstDistortion ≤
      ((2 : ℝ) ^ ((targetLevel M : ℤ) + 1) * Real.sqrt 3) / ((N : ℝ) + 1) := by
  classical
  let K := Nat.log 2 (N + 1)
  have hLK : targetLevel M ≤ K := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hKcard : 2 ^ K - 1 ≤ N := by
    have hle : 2 ^ K ≤ N + 1 := Nat.pow_log_le_self 2 (by omega)
    omega
  have : Nonempty (orthTargetClass M W hW) := (orthTargetClass_nonempty M W hW).to_subtype
  have hstep1 : (jointTruncationCodec hN W hW).worstDistortion ≤
      (2 : ℝ) ^ (targetLevel M : ℤ) * Real.sqrt 3 * (2 : ℝ) ^ (-(K : ℤ)) := by
    rw [Codec.worstDistortion_def]
    refine ciSup_le fun h ↦ ?_
    let b₀ := Classical.choose (h.2 : ∃ b : SignSeq, orthTargetElem M W hW b = h.1)
    have hb₀ : orthTargetElem M W hW b₀ = h.1 :=
      Classical.choose_spec (h.2 : ∃ b : SignSeq, orthTargetElem M W hW b = h.1)
    have happly : (jointTruncationCodec hN W hW).apply h =
        jointTruncElem M W hW K (fun l m ↦ b₀ l.val m) := by
      rw [Codec.apply_def]
      dsimp only [jointTruncationCodec]
      set p := fun (l : Fin K) (m : Fin (2 ^ l.val)) ↦ b₀ l.val m
      split_ifs with hex
      · exact congrArg (jointTruncElem M W hW K)
          (jointTruncEmbed_injective _ N _ (Classical.choose_spec hex))
      · exact False.elim (hex ⟨p, rfl⟩)
    rw [happly]
    change ‖h.1 - jointTruncElem M W hW K (fun l m ↦ b₀ l.val m)‖ ≤ _
    rw [← hb₀]
    exact norm_orthTargetElem_sub_jointTruncElem_le hM W hW K hLK b₀
  have hlt : (N : ℝ) + 1 < 2 * (2 : ℝ) ^ K := by
    have hnat : N + 1 < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) (N + 1)
    have hreal : (N : ℝ) + 1 < (2 ^ (K + 1) : ℕ) := by exact_mod_cast hnat
    simpa [pow_succ'] using hreal
  have hinv : (2 : ℝ) ^ (-(K : ℤ)) ≤ 2 / ((N : ℝ) + 1) := by
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_le_div_iff₀ h2K hN1]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinv
    (by positivity : 0 ≤ (2 : ℝ) ^ (targetLevel M : ℤ) * Real.sqrt 3)
  have hrhs : (2 : ℝ) ^ (targetLevel M : ℤ) * Real.sqrt 3 * (2 / ((N : ℝ) + 1)) =
      ((2 : ℝ) ^ ((targetLevel M : ℤ) + 1) * Real.sqrt 3) / ((N : ℝ) + 1) := by
    rw [zpow_add₀ (by norm_num), zpow_one]
    ring
  linarith

/-- Joint approximation upper bound (`thm:wavelet_joint`). -/
theorem wavelet_joint {M N : ℕ} (hM : 0 < M) (hN : 2 ^ targetLevel M ≤ N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) :
    jointMinimaxDistortion M (orthTargetClass M W hW) N ≤
      ((2 : ℝ) ^ ((targetLevel M : ℤ) + 1) * Real.sqrt 3) / ((N : ℝ) + 1) := by
  have hneF : (orthTargetClass M W hW).Nonempty := orthTargetClass_nonempty M W hW
  have : Nonempty (orthTargetClass M W hW) := hneF.to_subtype
  have hbdd : BddBelow (Set.range fun c : JointCodec M (orthTargetClass M W hW) N ↦
      c.worstDistortion) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c, rfl⟩
    dsimp only
    rw [Codec.worstDistortion_def]
    exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  change minimaxDistortion (Lp (Fin M → ℝ) ⊤ unitMeasure) (orthTargetClass M W hW) N ≤ _
  rw [minimaxDistortion_def]
  exact (ciInf_le hbdd (jointTruncationCodec hN W hW)).trans
    (jointTruncationCodec_worstDistortion_le hM hN W hW)

end Papers.arxiv_2606_16028
