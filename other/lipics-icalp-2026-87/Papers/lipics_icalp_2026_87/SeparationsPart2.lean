module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klim Efremenko, Gillat Kol, Raghuvansh R.
   Saxena, and Zhijun Zhang, "White-Box Adversarial Streaming Lower Bounds Beyond Two-Party
   Communication", lipics-icalp-2026-87, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.87.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_icalp_2026_87.Model
public import Papers.lipics_icalp_2026_87.Separations
import CslibFrontier.Computability.Communication.FoolingSet
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Lower Bounds (Section 6, Part 2)

This module proves the deterministic lower bounds from Section 6 of `lipics-icalp-2026-87`:
* `lemma_18_sd_lower`: `Ω((1/4 - w)^2 * n)` general deterministic communication lower bound for
  `SD_{n,w}` via probabilistic fooling set construction.
* `claim_21`, `claim_22`, `lemma_20_threeSI_lower`, `lemma_20_ene_lower`: `Ω(n)` one-way
  deterministic lower bound for `3SI_{n,t,w}` and `ENE_{n,t,w}`.
-/

public section

namespace Papers.lipics_icalp_2026_87

open Finset
open scoped NNReal ENNReal

section Helpers

private lemma clog_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  let k := Nat.clog 2 m
  by_cases hk0 : k = 0
  · have hpos : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) hpos
    have hk_eq : (Nat.clog 2 m : ℝ) = 0 := by exact_mod_cast hk0
    linarith
  · have hnot : ¬ (m ≤ 2 ^ (k - 1)) := by
      intro hle
      have hle_k : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    have hpow_lt : (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) < (m : ℝ) := by
      have h1 : 2 ^ (k - 1) < m := Nat.lt_of_not_le hnot
      have h2r : (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) = ((2 ^ (k - 1) : ℕ) : ℝ) := by norm_cast
      rw [h2r]
      exact_mod_cast h1
    have hlog_gt : ((k - 1 : ℕ) : ℝ) < Real.logb 2 (m : ℝ) :=
      (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr hpow_lt
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
    linarith

private lemma log_two_lt_one_p2 : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.add_one_lt_exp one_ne_zero]

private lemma toReal_toOuterMeasure_le_one_p2 {α : Type*} (μ : PMF α) (E : Set α) :
    (μ.toOuterMeasure E).toReal ≤ 1 := by
  have h1 := Cslib.Probability.PMF.toOuterMeasure_le_one μ E
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)

private lemma toReal_toOuterMeasure_bind_le_p2 {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (E : Set β) {B : ℝ} (hB : ∀ a, ((f a).toOuterMeasure E).toReal ≤ B) :
    ((μ.bind f).toOuterMeasure E).toReal ≤ B := by
  obtain ⟨a₀, _⟩ := μ.support_nonempty
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg.trans (hB a₀)
  have hle : (μ.bind f).toOuterMeasure E ≤ ENNReal.ofReal B := by
    rw [PMF.toOuterMeasure_bind_apply]
    calc ∑' a, μ a * (f a).toOuterMeasure E
        ≤ ∑' a, μ a * ENNReal.ofReal B := by
          refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
          exact (ENNReal.le_ofReal_iff_toReal_le
            (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hB0).mpr (hB a)
      _ = ENNReal.ofReal B := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  exact ENNReal.toReal_le_of_le_ofReal hB0 hle

private lemma runFrom_cons_toReal_le_p2 {σ α β R : Type*} (S : WhiteBoxStreaming σ α β R)
    {m : ℕ} (q : σ) (pick : PMF α) (next : α → R → StreamingAdversary α R m)
    (E : Set (List α × β)) {B : ℝ}
    (hB : ∀ a : α, ∀ r : R,
      ((S.runFrom (S.update q a r) (next a r)).toOuterMeasure {p | (a :: p.1, p.2) ∈ E}).toReal ≤
        B) :
    ((S.runFrom q (.cons pick next)).toOuterMeasure E).toReal ≤ B := by
  rw [WhiteBoxStreaming.runFrom_cons]
  refine toReal_toOuterMeasure_bind_le_p2 pick _ E fun a =>
    toReal_toOuterMeasure_bind_le_p2 S.rand _ E fun r => ?_
  have heq :
      ((S.runFrom (S.update q a r) (next a r)).map fun p => (a :: p.1, p.2)).toOuterMeasure E =
        (S.runFrom (S.update q a r) (next a r)).toOuterMeasure {p | (a :: p.1, p.2) ∈ E} :=
    PMF.toOuterMeasure_map_apply _ _ _
  change (((S.runFrom (S.update q a r) (next a r)).map fun p =>
    (a :: p.1, p.2)).toOuterMeasure E).toReal ≤ B
  rw [heq]
  exact hB a r

private lemma runFrom_cons_split_p2 {σ α β R : Type*} (S : WhiteBoxStreaming σ α β R)
    {m : ℕ} (q : σ) (pick : PMF α) (next : α → R → StreamingAdversary α R m)
    (E : Set (List α × β)) {B : ℝ}
    (hB : ∀ a : α,
      ((S.rand.bind fun r =>
        (S.runFrom (S.update q a r) (next a r)).map fun p => (a :: p.1,
          p.2)).toOuterMeasure E).toReal ≤ B) :
    ((S.runFrom q (.cons pick next)).toOuterMeasure E).toReal ≤ B := by
  rw [WhiteBoxStreaming.runFrom_cons]
  exact toReal_toOuterMeasure_bind_le_p2 pick _ E hB

end Helpers

section Lemma18AndLemma20

/-- **Lemma 18**: for `n ≥ 1` and `w ∈ (0, 1/4)`, any deterministic communication protocol
(not necessarily one-way) for `SD_{n,w}` requires `Ω((1/4 - w)^2 * n)` bits of communication. -/
theorem lemma_18_sd_lower {n : ℕ} {w : ℝ} (hn : 1 ≤ n) (hw0 : 0 < w) (hw1 : w < 1 / 4)
    (P : Cslib.Communication.Protocol (Finset (Fin n)) (Finset (Fin n)) Bool)
    (hP : ∀ X_A X_B : Finset (Fin n), sdRel n w X_A X_B (P.run X_A X_B)) :
    (1 / 4 - w) ^ 2 * (n : ℝ) / Real.log 2 - 1 < (P.depth : ℝ) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := 1 / 4 - w
  have hδ : 0 < δ := sub_pos.mpr hw1
  by_cases hsmall : Real.exp (δ ^ 2 * (n : ℝ)) < 2
  · have hlt : δ ^ 2 * (n : ℝ) < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hsmall
    have hdiv : δ ^ 2 * (n : ℝ) / Real.log 2 < 1 := (div_lt_one hlog2).mpr hlt
    have hC0 : (0 : ℝ) ≤ P.depth := Nat.cast_nonneg P.depth
    linarith
  · have h2le : 2 ≤ Real.exp (δ ^ 2 * (n : ℝ)) := not_lt.mp hsmall
    let m : ℕ := Nat.floor (Real.exp (δ ^ 2 * (n : ℝ)))
    have hm2 : 2 ≤ m := Nat.le_floor h2le
    have hm_le_exp : (m : ℝ) ≤ Real.exp (δ ^ 2 * (n : ℝ)) := Nat.floor_le (by positivity)
    let P_0 : PMF (Bool × Bool) := Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)
    let P_2 : PMF (Fin n → Bool × Bool) := Cslib.Probability.PMF.pi (fun _ : Fin n => P_0)
    let score : Fin n → Bool × Bool → ℝ := fun _ p => if p = (true, false) then 1 else 0
    have hscore : ∀ i p, p ∈ P_0.support → score i p ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ p _; rcases p with ⟨_ | _, _ | _⟩ <;> simp [score]
    have hmean1 : ∀ i : Fin n, ∑ p : Bool × Bool, (P_0 p).toReal * score i p = 1 / 4 := by
      intro _
      have hp0 : ∀ p : Bool × Bool, (P_0 p).toReal = 1 / 4 := fun p => by
        simp [P_0, Cslib.Probability.PMF.uniformOfFintype_apply]
      rw [Fintype.sum_prod_type]
      simp [score, hp0]
    have hmean_ge : (n : ℝ) / 4 ≤ ∑ i : Fin n, ∑ p : Bool × Bool, (P_0 p).toReal * score i p := by
      simp only [Finset.sum_congr rfl fun i _ => hmean1 i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      linarith
    let B4 : Finset (Fin n → Bool × Bool) :=
      Finset.univ.filter fun h => (#{ i : Fin n | h i = (true, false) } : ℝ) < (n : ℝ) * w
    have hB4_sub : (B4 : Set (Fin n → Bool × Bool)) ⊆
        { h : Fin n → Bool × Bool |
          ∑ i : Fin n, score i (h i) ≤ (1 - (1 - 4 * w)) * ((n : ℝ) / 4) } := by
      intro h hh
      simp only [Finset.mem_coe, B4, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      simp only [Set.mem_ofPred_eq]
      have hsum : ∑ i : Fin n, score i (h i) = (#{ i : Fin n | h i = (true, false) } : ℝ) := by
        simp [score, Finset.sum_boole]
      rw [hsum]
      linarith
    have hB4_prob : (P_2.toOuterMeasure (B4 : Set (Fin n → Bool × Bool))).toReal ≤
        Real.exp (- (2 * δ ^ 2 * (n : ℝ))) := by
      have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin n => P_0) score hscore
        hmean_ge (by linarith : 0 ≤ 1 - 4 * w)
      have hmono := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono P_2 hB4_sub).trans hch
      refine hmono.trans_eq ?_
      congr 1
      dsimp [δ]
      ring
    have hP2_eq : ∀ h : Fin n → Bool × Bool, (P_2 h).toReal = 1 / ((4 : ℝ) ^ n) := by
      intro h
      change (Cslib.Probability.PMF.pi (fun _ : Fin n => P_0) h).toReal = _
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      have hterm : ∀ i : Fin n, (P_0 (h i)).toReal = (1 / 4 : ℝ) := fun i => by
        simp [P_0, Cslib.Probability.PMF.uniformOfFintype_apply]
      simp [hterm]
    have hB4_card : (B4.card : ℝ) / (4 : ℝ) ^ n ≤ Real.exp (- (2 * δ ^ 2 * (n : ℝ))) := by
      have h_eq : (P_2.toOuterMeasure (B4 : Set (Fin n → Bool × Bool))).toReal =
          (B4.card : ℝ) / (4 : ℝ) ^ n := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        simp only [Finset.mem_coe]
        rw [← Finset.sum_filter (p := (· ∈ B4)) (f := fun x => (P_2 x).toReal)]
        have hflt : Finset.univ.filter (· ∈ B4) = B4 := by ext x; simp
        rw [hflt]
        simp [hP2_eq, div_eq_mul_inv]
      rw [← h_eq]
      exact hB4_prob
    let Ω := Fin m → Fin n → Bool
    let pairs := Finset.univ.filter fun uv : Fin m × Fin m => uv.1 ≠ uv.2
    let Bad (uv : Fin m × Fin m) : Finset Ω :=
      Finset.univ.filter fun f => (fun i => (f uv.1 i, f uv.2 i)) ∈ B4
    have hBad_card : ∀ u v : Fin m, u ≠ v →
        (Bad (u, v)).card = B4.card * (2 ^ n) ^ (m - 2) := by
      intro u v huv
      let Rest := { k : Fin m // k ≠ u ∧ k ≠ v }
      let e : Ω ≃ (Fin n → Bool × Bool) × (Rest → Fin n → Bool) :=
        { toFun := fun f => (fun i => (f u i, f v i), fun k => f k.1)
          invFun := fun (h, g) k =>
            if hku : k = u then fun i => (h i).1
            else if hkv : k = v then fun i => (h i).2
            else g ⟨k, hku, hkv⟩
          left_inv := fun f => by
            funext k i
            dsimp
            by_cases h1 : k = u
            · simp [h1]
            · by_cases h2 : k = v
              · subst h2; simp [h1]
              · simp [h1, h2]
          right_inv := fun ⟨h, g⟩ => by
            ext1
            · funext i; simp [huv.symm]
            · funext ⟨k, hk1, hk2⟩; simp [hk1, hk2] }
      have hbad_eq : (Bad (u, v)).card =
          B4.card * Fintype.card (Rest → Fin n → Bool) := by
        have himg : (Bad (u, v)).map e.toEmbedding =
            B4 ×ˢ (Finset.univ : Finset (Rest → Fin n → Bool)) := by
          ext ⟨h, g⟩
          simp only [Bad, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.coe_toEmbedding, Finset.mem_product, and_true]
          constructor
          · rintro ⟨f, hf, hfe⟩
            have hfst : h = fun i => (f u i, f v i) := (congrArg Prod.fst hfe).symm
            rwa [hfst]
          · intro hh
            refine ⟨e.symm (h, g), ?_, e.apply_symm_apply _⟩
            have h1 : (fun i => (e.symm (h, g) u i, e.symm (h, g) v i)) = h := by
              funext i; simp [e, huv.symm]
            simpa [h1] using hh
        rw [← Finset.card_map e.toEmbedding, himg, Finset.card_product, Finset.card_univ]
      have hcard_rest : Fintype.card Rest = m - 2 := by
        let S : Finset (Fin m) := Finset.univ \ {u, v}
        have hScard : S.card = m - 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_pair huv]
        let eqRest : Rest ≃ S :=
          { toFun := fun k => ⟨k.1, by simp [S, k.2.1, k.2.2]⟩
            invFun := fun k => ⟨k.1, by
              have hmem := k.2
              simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, true_and, not_or] at hmem
              exact hmem⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        exact (Fintype.card_congr eqRest).trans (by simp) |>.trans hScard
      have hrest_pow : Fintype.card (Rest → Fin n → Bool) = (2 ^ n) ^ (m - 2) := by
        simp [Fintype.card_bool, Fintype.card_fin, hcard_rest]
      rw [hbad_eq, hrest_pow]
    have hΩ_card : Fintype.card Ω = 4 ^ n * (2 ^ n) ^ (m - 2) := by
      have hm_eq : m = 2 + (m - 2) := by omega
      calc Fintype.card Ω = (2 ^ n) ^ m := by
            simp [Ω, Fintype.card_bool, Fintype.card_fin]
        _ = (2 ^ n) ^ (2 + (m - 2)) := by rw [← hm_eq]
        _ = (2 ^ n) ^ 2 * (2 ^ n) ^ (m - 2) := pow_add _ _ _
        _ = 4 ^ n * (2 ^ n) ^ (m - 2) := by
            congr 1
            rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm n 2]
    have hpairs_card : pairs.card ≤ m * (m - 1) := by
      have hle : pairs.card ≤ Fintype.card (Fin m × Fin m) - m := by
        let diag := Finset.univ.image fun u : Fin m => (u, u)
        have hdisj : Disjoint pairs diag := by
          rw [Finset.disjoint_left]
          intro ⟨u, v⟩ hp hd
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [diag, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at hd
          rcases hd with ⟨w, rfl, rfl⟩
          exact hp rfl
        have hdiag_card : diag.card = m := by
          rw [Finset.card_image_of_injective _ fun _ _ h => by simpa using congrArg Prod.fst h,
            Finset.card_univ, Fintype.card_fin]
        have hunion : pairs.card + diag.card ≤ (Finset.univ : Finset (Fin m × Fin m)).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_univ _
        rw [Finset.card_univ, hdiag_card] at hunion
        exact Nat.le_sub_of_add_le hunion
      have heq_mul : m * m - m = m * (m - 1) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      simpa [Fintype.card_prod, Fintype.card_fin, heq_mul] using hle
    let AllBad := pairs.biUnion Bad
    have hAllBad_lt : AllBad.card < Fintype.card Ω := by
      have hsum_nat : AllBad.card ≤ pairs.card * (B4.card * (2 ^ n) ^ (m - 2)) := by
        calc AllBad.card
            ≤ ∑ uv ∈ pairs, (Bad uv).card := Finset.card_biUnion_le
          _ = ∑ _uv ∈ pairs, B4.card * (2 ^ n) ^ (m - 2) := by
              refine Finset.sum_congr rfl fun ⟨u, v⟩ huv => ?_
              exact hBad_card u v (Finset.mem_filter.mp huv).2
          _ = pairs.card * (B4.card * (2 ^ n) ^ (m - 2)) := by
              simp [Finset.sum_const, smul_eq_mul]
      have hsum_r : (AllBad.card : ℝ) ≤
          (pairs.card : ℝ) * ((B4.card : ℝ) / (4 : ℝ) ^ n *
            ((4 : ℝ) ^ n * ((2 ^ n) ^ (m - 2) : ℝ))) := by
        have hnat_r : (AllBad.card : ℝ) ≤
            ((pairs.card * (B4.card * (2 ^ n) ^ (m - 2)) : ℕ) : ℝ) := by
          exact_mod_cast hsum_nat
        push_cast at hnat_r
        have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
        refine hnat_r.trans_eq ?_
        field_simp
      have hpairs_lt : (pairs.card : ℝ) * Real.exp (- (2 * δ ^ 2 * (n : ℝ))) < 1 := by
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hm_r : (pairs.card : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
          have h1 : (pairs.card : ℝ) ≤ ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hpairs_card
          simpa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] using h1
        have hmm : (m : ℝ) * ((m : ℝ) - 1) < (m : ℝ) ^ 2 := by nlinarith
        have hexp_sq : (m : ℝ) ^ 2 ≤ Real.exp (2 * δ ^ 2 * (n : ℝ)) := by
          calc (m : ℝ) ^ 2 ≤ (Real.exp (δ ^ 2 * (n : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_exp 2
            _ = Real.exp (2 * δ ^ 2 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        have hprod1 : Real.exp (2 * δ ^ 2 * (n : ℝ)) * Real.exp (- (2 * δ ^ 2 * (n : ℝ))) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc (pairs.card : ℝ) * Real.exp (- (2 * δ ^ 2 * (n : ℝ)))
            ≤ (m : ℝ) * ((m : ℝ) - 1) * Real.exp (- (2 * δ ^ 2 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hm_r (Real.exp_pos _).le
          _ < (m : ℝ) ^ 2 * Real.exp (- (2 * δ ^ 2 * (n : ℝ))) :=
              mul_lt_mul_of_pos_right hmm (Real.exp_pos _)
          _ ≤ Real.exp (2 * δ ^ 2 * (n : ℝ)) * Real.exp (- (2 * δ ^ 2 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hexp_sq (Real.exp_pos _).le
          _ = 1 := hprod1
      have hΩ_pos : (0 : ℝ) < (4 : ℝ) ^ n * ((2 ^ n) ^ (m - 2) : ℝ) := by positivity
      have hlt_r : (AllBad.card : ℝ) < (Fintype.card Ω : ℝ) := by
        have hΩ_r : (Fintype.card Ω : ℝ) = (4 : ℝ) ^ n * ((2 ^ n) ^ (m - 2) : ℝ) := by
          exact_mod_cast hΩ_card
        calc (AllBad.card : ℝ)
            ≤ (pairs.card : ℝ) * (Real.exp (- (2 * δ ^ 2 * (n : ℝ))) *
                ((4 : ℝ) ^ n * ((2 ^ n) ^ (m - 2) : ℝ))) := by
              refine hsum_r.trans ?_
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hB4_card hΩ_pos.le) (Nat.cast_nonneg _)
          _ = ((pairs.card : ℝ) * Real.exp (- (2 * δ ^ 2 * (n : ℝ)))) *
                ((4 : ℝ) ^ n * ((2 ^ n) ^ (m - 2) : ℝ)) := by ring
          _ < 1 * ((4 : ℝ) ^ n * ((2 ^ n) ^ (m - 2) : ℝ)) :=
              mul_lt_mul_of_pos_right hpairs_lt hΩ_pos
          _ = (Fintype.card Ω : ℝ) := by rw [one_mul, ← hΩ_r]
      exact_mod_cast hlt_r
    have hne : (Finset.univ \ AllBad).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨f, hf_mem⟩ := hne
    have hf_notBad : f ∉ AllBad := (Finset.mem_sdiff.mp hf_mem).2
    let X : Fin m → Finset (Fin n) := fun u => Finset.univ.filter fun i => f u i = true
    let Y : Fin m → Finset (Fin n) := fun u => (X u)ᶜ
    have hdiag_false : ∀ u : Fin m, P.run (X u) (Y u) = false := fun u =>
      (hP (X u) (Y u)).1 (by
        have hdisj : X u ∩ Y u = ∅ := by ext i; simp [Y]
        rw [hdisj, Finset.card_empty])
    have hoff_ge : ∀ u v : Fin m, u ≠ v → (n : ℝ) * w ≤ ((X u ∩ Y v).card : ℝ) := by
      intro u v huv
      have hnot : f ∉ Bad (u, v) := fun hbad =>
        hf_notBad (Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩,
          hbad⟩)
      simp only [Bad, B4, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hinter_eq : X u ∩ Y v = Finset.univ.filter fun i => f u i = true ∧ f v i = false := by
        ext i
        simp only [X, Y, Finset.mem_inter, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and, Bool.not_eq_true]
      simpa [hinter_eq] using hnot
    have hoff_true : ∀ u v : Fin m, u ≠ v → P.run (X u) (Y v) = true := fun u v huv =>
      (hP (X u) (Y v)).2 (hoff_ge u v huv)
    let S := Finset.univ.image fun u : Fin m => (X u, Y u)
    have hpair_inj : Function.Injective fun u : Fin m => (X u, Y u) := by
      intro u v heq
      by_contra huv
      have h0 : ((X u ∩ Y u).card : ℝ) = 0 := by
        have hdisj : X u ∩ Y u = ∅ := by ext i; simp [Y]
        rw [hdisj, Finset.card_empty, Nat.cast_zero]
      have hge := hoff_ge u v huv
      have hYv : Y v = Y u := (congrArg Prod.snd heq).symm
      rw [hYv, h0] at hge
      have hnw_pos : (0 : ℝ) < (n : ℝ) * w := by positivity
      linarith
    have hS_fool : Cslib.Communication.IsFoolingSet P.run false S := by
      refine ⟨?_, ?_⟩
      · rintro ⟨A, B⟩ hmem
        rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
        rw [← hu]
        exact hdiag_false u
      · rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 hev1 _
        rcases Finset.mem_image.mp h1 with ⟨u, _, hu1⟩
        rcases Finset.mem_image.mp h2 with ⟨v, _, hv2⟩
        rw [← hu1, ← hv2] at hev1 ⊢
        by_cases huv : u = v
        · rw [huv]
        · exact absurd (hoff_true u v huv ▸ hev1) (by decide)
    have hwitness : ∃ x y, P.run x y ≠ false :=
      ⟨X ⟨0, by omega⟩, Y ⟨1, by omega⟩, by
        rw [hoff_true ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])]
        decide⟩
    have hlt_pow := hS_fool.card_lt_two_pow rfl hwitness
    rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_univ, Fintype.card_fin] at hlt_pow
    have hm_gt : Real.exp (δ ^ 2 * (n : ℝ)) / 2 < (m : ℝ) := by
      have hexp1 : Real.exp (δ ^ 2 * (n : ℝ)) - 1 < (m : ℝ) := by
        linarith [Nat.lt_floor_add_one (Real.exp (δ ^ 2 * (n : ℝ)))]
      linarith
    have hlt_r : Real.exp (δ ^ 2 * (n : ℝ)) / 2 < (2 : ℝ) ^ P.depth :=
      hm_gt.trans (by exact_mod_cast hlt_pow)
    have hlog_lt := Real.log_lt_log (by positivity) hlt_r
    rw [Real.log_div (by positivity) (by norm_num), Real.log_exp, Real.log_pow] at hlog_lt
    have hdiv := div_lt_div_of_pos_right hlog_lt hlog2
    rw [sub_div, div_self hlog2.ne', mul_div_cancel_right₀ _ hlog2.ne'] at hdiv
    simpa [δ] using hdiv

private lemma binEntropy_small_lt {y A : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hyA : 4 * Real.exp 1 * y < A ^ 2) (hA : 0 < A) :
    Real.binEntropy y < A := by
  have h1 := Cslib.binEntropy_le_mul_log_exp_one_div hy0 hy1
  let u := Real.sqrt (Real.exp 1 / y)
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have husq : u ^ 2 = Real.exp 1 / y := Real.sq_sqrt (by positivity)
  have hlog : Real.log (Real.exp 1 / y) ≤ 2 * u := by
    rw [← husq, Real.log_pow]
    push_cast
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
    linarith
  have hprod_sq : (2 * y * u) ^ 2 = 4 * Real.exp 1 * y := by
    calc (2 * y * u) ^ 2 = 4 * y ^ 2 * u ^ 2 := by ring
      _ = 4 * y ^ 2 * (Real.exp 1 / y) := by rw [husq]
      _ = 4 * Real.exp 1 * y := by field_simp
  have hlt_sq : (2 * y * u) ^ 2 < A ^ 2 := by rw [hprod_sq]; exact hyA
  have h2yu_lt : 2 * y * u < A := by
    by_contra hge
    push Not at hge
    have : A ^ 2 ≤ (2 * y * u) ^ 2 := pow_le_pow_left₀ hA.le hge 2
    linarith
  have h2 : y * Real.log (Real.exp 1 / y) ≤ 2 * y * u := by
    calc y * Real.log (Real.exp 1 / y) ≤ y * (2 * u) := mul_le_mul_of_nonneg_left hlog hy0.le
      _ = 2 * y * u := by ring
  linarith

/-- **Claim 21**: for `w ∈ (0, 1/4)`, there exists a universal constant `z ∈ (0, w)` and `c₀ > 0`
such that for any `n ≥ 1` and any Alice message function `f_A : Finset (Fin n) → BitString C`
with `C ≤ c₀ * n - 3`, there exist `m_A` and `X_B` with `|X_B| ≥ n * w` such that every subset
`X' ⊆ X_B` of size at most `n * z` misses some `X_A ∈ Z_A[m_A]`. -/
theorem claim_21 {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1 / 4) :
    ∃ z : ℝ, 0 < z ∧ z < w ∧ ∃ c₀ > 0, ∀ {n C : ℕ}, 1 ≤ n →
      (C : ℝ) ≤ c₀ * (n : ℝ) - 3 →
      ∀ f_A : Finset (Fin n) → Cslib.BitString C,
        ∃ m_A : Cslib.BitString C, ∃ X_B : Finset (Fin n), (n : ℝ) * w ≤ (X_B.card : ℝ) ∧
          ∀ X' ⊆ X_B, (X'.card : ℝ) ≤ (n : ℝ) * z →
            ∃ X_A : Finset (Fin n), f_A X_A = m_A ∧
              (n : ℝ) * w ≤ ((X_A ∩ X_B).card : ℝ) ∧ X_A ∩ X' = ∅ := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := 1 / 4 - w
  have hδ : 0 < δ := sub_pos.mpr hw1
  let A : ℝ := δ ^ 2 / 2
  have hA : 0 < A := by positivity
  let z : ℝ := min (1 / 4) (min (w / 2) (A ^ 2 / (8 * Real.exp 1)))
  have hz0 : 0 < z := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hzw : z < w := (min_le_right _ _ |>.trans (min_le_left _ _)).trans_lt (by linarith)
  have hz_half : z ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hz_lt1 : z < 1 := hz_half.trans_lt (by norm_num)
  have hbin : Real.binEntropy z < A := by
    refine binEntropy_small_lt hz0 hz_lt1 ?_ hA
    have hz_a : z ≤ A ^ 2 / (8 * Real.exp 1) := (min_le_right _ _).trans (min_le_right _ _)
    calc 4 * Real.exp 1 * z ≤ 4 * Real.exp 1 * (A ^ 2 / (8 * Real.exp 1)) := by
          exact mul_le_mul_of_nonneg_left hz_a (by positivity)
      _ = A ^ 2 / 2 := by field_simp; ring
      _ < A ^ 2 := by nlinarith [sq_pos_of_pos hA]
  let c₀ : ℝ := δ ^ 2 / (2 * Real.log 2)
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨z, hz0, hzw, c₀, hc₀, fun {n C} hn hC f_A => ?_⟩
  by_contra hno
  push Not at hno
  let r : ℕ := Nat.floor ((n : ℝ) * z)
  let Small := { X' : Finset (Fin n) // X'.card ≤ r }
  let S_all := Finset.univ.filter fun X' : Finset (Fin n) => X'.card ≤ r
  have hSmall_card : Fintype.card Small ≤ ∑ u ∈ Finset.range (r + 1), n.choose u := by
    have hcard_eq : Fintype.card Small = S_all.card := by
      rw [Fintype.card_subtype]
    have hsub : S_all = (Finset.range (r + 1)).biUnion
        (fun u => Finset.powersetCard u Finset.univ) := by
      ext X'
      simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨X'.card, h, rfl⟩, fun ⟨u, hu, heq⟩ => heq ▸ hu⟩
    rw [hcard_eq, hsub]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ => ?_)
    simp [Finset.card_powersetCard]
  have hr_le : (r : ℝ) ≤ z * (n : ℝ) := by
    simpa [mul_comm] using Nat.floor_le (by positivity : 0 ≤ (n : ℝ) * z)
  have hexp_le : (Fintype.card Small : ℝ) ≤ Real.exp ((n : ℝ) * Real.binEntropy z) := by
    have h1 : (Fintype.card Small : ℝ) ≤ ∑ u ∈ Finset.range (r + 1), (n.choose u : ℝ) := by
      exact_mod_cast hSmall_card
    exact h1.trans (Cslib.sum_choose_le_exp_mul_binEntropy hz0.le hz_half hr_le)
  let B := Nat.clog 2 (Fintype.card Small)
  have hB_card : Fintype.card Small ≤ Fintype.card (Cslib.BitString B) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  obtain ⟨encB⟩ := Function.Embedding.nonempty_of_card_le hB_card
  let small0 : Small := ⟨∅, Nat.zero_le r⟩
  have : Nonempty Small := ⟨small0⟩
  let decB : Cslib.BitString B → Small := Function.invFun encB
  have hdecB_left : ∀ s : Small, decB (encB s) = s :=
    Function.leftInverse_invFun encB.injective
  let pickBob : Cslib.BitString C → Finset (Fin n) → Small := fun m_A X_B =>
    if hXB : (n : ℝ) * w ≤ (X_B.card : ℝ) then
      let s := Classical.choose (hno m_A X_B hXB)
      ⟨s, Nat.le_floor ((Classical.choose_spec (hno m_A X_B hXB)).2.1)⟩
    else small0
  let P_SD : Cslib.Communication.Protocol (Finset (Fin n)) (Finset (Fin n)) Bool :=
    Cslib.Communication.Protocol.aliceSend C f_A fun m_A =>
      Cslib.Communication.Protocol.bobSend B (fun X_B => encB (pickBob m_A X_B)) fun m_B =>
        Cslib.Communication.Protocol.alice (fun X_A => decide ((X_A ∩ (decB m_B).1).Nonempty))
          (Cslib.Communication.Protocol.output false)
          (Cslib.Communication.Protocol.output true)
  have hP_sd : ∀ X_A X_B : Finset (Fin n), sdRel n w X_A X_B (P_SD.run X_A X_B) := by
    intro X_A X_B
    have hrun : P_SD.run X_A X_B = decide ((X_A ∩ (pickBob (f_A X_A) X_B).1).Nonempty) := by
      simp only [P_SD, Cslib.Communication.Protocol.run_aliceSend,
        Cslib.Communication.Protocol.run_bobSend, Cslib.Communication.Protocol.run_alice,
        Cslib.Communication.Protocol.run_output, hdecB_left]
      cases decide ((X_A ∩ (pickBob (f_A X_A) X_B).1).Nonempty) <;> rfl
    rw [hrun]
    refine ⟨fun h0 => ?_, fun hge => ?_⟩
    · have hsub : (pickBob (f_A X_A) X_B).1 ⊆ X_B := by
        dsimp only [pickBob]
        split_ifs with hXB
        · exact (Classical.choose_spec (hno (f_A X_A) X_B hXB)).1
        · exact Finset.empty_subset _
      have hinter0 : X_A ∩ (pickBob (f_A X_A) X_B).1 = ∅ := by
        rw [← Finset.card_eq_zero]
        have hle := Finset.card_le_card
          (Finset.inter_subset_inter (Subset.rfl : X_A ⊆ X_A) hsub)
        omega
      simp [hinter0]
    · have hXB : (n : ℝ) * w ≤ (X_B.card : ℝ) := by
        have hle : (X_A ∩ X_B).card ≤ X_B.card := Finset.card_le_card Finset.inter_subset_right
        exact hge.trans (by exact_mod_cast hle)
      have hne_inter : X_A ∩ (pickBob (f_A X_A) X_B).1 ≠ ∅ := by
        dsimp only [pickBob]
        simp only [hXB, ↓reduceDIte]
        exact Finset.nonempty_iff_ne_empty.mp
          ((Classical.choose_spec (hno (f_A X_A) X_B hXB)).2.2 X_A rfl hge)
      exact decide_eq_true (Finset.nonempty_iff_ne_empty.mpr hne_inter)
  have hdepth : P_SD.depth ≤ C + B + 1 := by
    refine (Cslib.Communication.Protocol.depth_aliceSend_le (d := B + 1) fun m_A => ?_).trans_eq
      (by ring)
    refine Cslib.Communication.Protocol.depth_bobSend_le (d := 1) fun m_B => ?_
    simp
  have hSmall_pos : 1 ≤ Fintype.card Small := Fintype.card_pos_iff.mpr ⟨small0⟩
  have hB_le : (B : ℝ) ≤ (n : ℝ) * A / Real.log 2 + 1 := by
    have h1 := clog_le_logb_add_one hSmall_pos
    have hlog_card : Real.logb 2 (Fintype.card Small : ℝ) ≤
      (n : ℝ) * Real.binEntropy z / Real.log 2 := by
      rw [Real.logb]
      have hlog := Real.log_le_log (by exact_mod_cast hSmall_pos) hexp_le
      rw [Real.log_exp] at hlog
      exact div_le_div_of_nonneg_right hlog hlog2.le
    have hbin_le : (n : ℝ) * Real.binEntropy z / Real.log 2 ≤ (n : ℝ) * A / Real.log 2 := by
      gcongr
    linarith
  have hlb := lemma_18_sd_lower hn hw0 hw1 P_SD hP_sd
  have hdepth_r : (P_SD.depth : ℝ) ≤ (C : ℝ) + (B : ℝ) + 1 := by exact_mod_cast hdepth
  have hc0_eq : δ ^ 2 * (n : ℝ) / Real.log 2 = c₀ * (n : ℝ) + (n : ℝ) * A / Real.log 2 := by
    dsimp [c₀, A]
    ring
  linarith

/-- **Claim 22**: for fixed `X_B` with `|X_B| ≥ n * w`, `z ∈ (0, w)`, and sufficiently large
constant `t = 2 ^ Nat.ceil (2 / z)`, any message function `M_B : (Fin n → Fin t) → BitString C`
with `C < n` admits two functions `g_B, g_B' : Fin n → Fin t` with the same message that agree
on at most `n * z` coordinates of `X_B`. -/
theorem claim_22 {n C : ℕ} {w z : ℝ} (hn : 1 ≤ n) (_hw0 : 0 < w) (hz0 : 0 < z) (hzw : z < w)
    (hCn : C < n) (X_B : Finset (Fin n)) (hXB : (n : ℝ) * w ≤ (X_B.card : ℝ)) :
    let t := 2 ^ Nat.ceil (2 / z)
    1 < t ∧ ∀ M_B : (Fin n → Fin t) → Cslib.BitString C,
      ∃ g_B g_B' : Fin n → Fin t,
        M_B g_B = M_B g_B' ∧
        ((X_B.filter fun i => g_B i = g_B' i).card : ℝ) ≤ (n : ℝ) * z := by
  classical
  let k := Nat.ceil (2 / z)
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  let t := 2 ^ k
  have ht2 : 2 ≤ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_pos
  refine ⟨by change 1 < t; omega, fun M_B => ?_⟩
  let r : ℕ := Nat.floor ((n : ℝ) * z)
  have hr_lt_XB : r < X_B.card := by
    have hr_le : (r : ℝ) ≤ (n : ℝ) * z := Nat.floor_le (by positivity)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlt_r : (r : ℝ) < (X_B.card : ℝ) :=
      hr_le.trans_lt (lt_of_lt_of_le (by nlinarith [hn_pos, hzw]) hXB)
    exact_mod_cast hlt_r
  have hr1_le : r + 1 ≤ X_B.card := hr_lt_XB
  let H := X_B → Fin t
  let ext0 (h : H) : Fin n → Fin t := fun i => if hi : i ∈ X_B then h ⟨i, hi⟩ else ⟨0, by omega⟩
  let M' : H → Cslib.BitString C := fun h => M_B (ext0 h)
  let Bad (h₀ : H) : Finset H :=
    Finset.univ.filter fun h => r + 1 ≤ #{ i : X_B | h i = h₀ i }
  have hBad_le : ∀ h₀ : H, (Bad h₀).card ≤ 2 ^ n * t ^ (X_B.card - (r + 1)) := by
    intro h₀
    let Subsets := Finset.powersetCard (r + 1) (Finset.univ : Finset X_B)
    let Piece (S : Finset X_B) : Finset H :=
      Finset.univ.filter fun h => ∀ i ∈ S, h i = h₀ i
    have hcover : Bad h₀ ⊆ Subsets.biUnion Piece := by
      intro h hh
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hh
      refine Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩
      · simp only [Subsets, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact hS_card
      · simp only [Piece, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        exact (Finset.mem_filter.mp (hS_sub hi)).2
    have hPiece_card : ∀ S ∈ Subsets, (Piece S).card ≤ t ^ (X_B.card - (r + 1)) := by
      intro S hS
      have hScard : S.card = r + 1 := (Finset.mem_powersetCard.mp hS).2
      let Rest := { i : X_B // i ∉ S }
      let proj : Piece S → (Rest → Fin t) := fun h i => h.1 i.1
      have hproj_inj : Function.Injective proj := by
        intro h₁ h₂ heq
        ext1
        funext i
        by_cases hi : i ∈ S
        · have h1 := (Finset.mem_filter.mp h₁.2).2 i hi
          have h2 := (Finset.mem_filter.mp h₂.2).2 i hi
          exact h1.trans h2.symm
        · exact congrFun heq ⟨i, hi⟩
      have hRest_card : Fintype.card Rest = X_B.card - (r + 1) := by
        let Sc : Finset X_B := Finset.univ \ S
        let eqRest : Rest ≃ Sc :=
          { toFun := fun i => ⟨i.1, by simp [Sc, i.2]⟩
            invFun := fun i => ⟨i.1, (Finset.mem_sdiff.mp i.2).2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        have h1 : Fintype.card Rest = Sc.card := (Fintype.card_congr eqRest).trans (by simp)
        rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe,
          hScard]
      have hle := Fintype.card_le_of_injective proj hproj_inj
      simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hRest_card] using hle
    calc (Bad h₀).card ≤ (Subsets.biUnion Piece).card := Finset.card_le_card hcover
      _ ≤ ∑ S ∈ Subsets, (Piece S).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ Subsets, t ^ (X_B.card - (r + 1)) := Finset.sum_le_sum hPiece_card
      _ = Subsets.card * t ^ (X_B.card - (r + 1)) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ n * t ^ (X_B.card - (r + 1)) := by
          refine Nat.mul_le_mul_right _ ?_
          have h1 : Subsets.card ≤ (Finset.univ : Finset (Finset X_B)).card :=
            Finset.card_le_univ _
          have h2 : (Finset.univ : Finset (Finset X_B)).card = 2 ^ X_B.card := by
            simp [Finset.card_univ]
          have hXB_le : X_B.card ≤ n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ X_B
          exact h1.trans (h2 ▸ Nat.pow_le_pow_right (by norm_num) hXB_le)
  have ht_pow_lt : 2 ^ C * (2 ^ n * t ^ (X_B.card - (r + 1))) < t ^ X_B.card := by
    have hk_r : (2 : ℝ) / z ≤ (k : ℝ) := Nat.le_ceil _
    have hr1_gt : (n : ℝ) * z < ((r + 1 : ℕ) : ℝ) := by
      simpa using Nat.lt_floor_add_one ((n : ℝ) * z)
    have hmul_gt : (2 : ℝ) * (n : ℝ) < (k : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      have h2n : 2 * (n : ℝ) = (2 / z) * ((n : ℝ) * z) := by field_simp
      rw [h2n]
      calc (2 / z) * ((n : ℝ) * z) ≤ (k : ℝ) * ((n : ℝ) * z) := by gcongr
        _ < (k : ℝ) * ((r + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_left hr1_gt (by positivity)
    have h2n_lt_kr : 2 * n < k * (r + 1) := by exact_mod_cast hmul_gt
    have hCn_lt : C + n < k * (r + 1) := by omega
    have hpow_lt : 2 ^ C * 2 ^ n < t ^ (r + 1) := by
      rw [← pow_add, show t ^ (r + 1) = 2 ^ (k * (r + 1)) by dsimp [t]; rw [← pow_mul]]
      exact Nat.pow_lt_pow_right (by decide) hCn_lt
    have hsub_add : (r + 1) + (X_B.card - (r + 1)) = X_B.card := Nat.add_sub_cancel' hr1_le
    calc 2 ^ C * (2 ^ n * t ^ (X_B.card - (r + 1)))
        = (2 ^ C * 2 ^ n) * t ^ (X_B.card - (r + 1)) := by ring
      _ < t ^ (r + 1) * t ^ (X_B.card - (r + 1)) :=
          Nat.mul_lt_mul_of_pos_right hpow_lt (pow_pos (by omega) _)
      _ = t ^ X_B.card := by rw [← pow_add, hsub_add]
  have hfiber_exists : ∃ m_B : Cslib.BitString C,
      2 ^ n * t ^ (X_B.card - (r + 1)) < (Finset.univ.filter fun h : H => M' h = m_B).card := by
    by_contra hle_all
    push Not at hle_all
    have hsum : (Finset.univ : Finset H).card =
        ∑ m_B : Cslib.BitString C, (Finset.univ.filter fun h : H => M' h = m_B).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := M') (fun _ _ => Finset.mem_univ _)]
    have hbound : (Finset.univ : Finset H).card ≤
        2 ^ C * (2 ^ n * t ^ (X_B.card - (r + 1))) := by
      rw [hsum]
      calc ∑ m_B : Cslib.BitString C, (Finset.univ.filter fun h : H => M' h = m_B).card
          ≤ ∑ _m_B : Cslib.BitString C, 2 ^ n * t ^ (X_B.card - (r + 1)) :=
            Finset.sum_le_sum fun m_B _ => hle_all m_B
        _ = 2 ^ C * (2 ^ n * t ^ (X_B.card - (r + 1))) := by
            simp [Finset.sum_const, smul_eq_mul, Fintype.card_bool, Fintype.card_fin]
    have hcard_H : (Finset.univ : Finset H).card = t ^ X_B.card := by
      simp [H, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨m_B, hm_B⟩ := hfiber_exists
  let F := Finset.univ.filter fun h : H => M' h = m_B
  have hF_pos : 0 < F.card := Nat.lt_of_le_of_lt (Nat.zero_le _) hm_B
  obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp hF_pos
  have hnot_sub : ¬ F ⊆ Bad h₀ := fun hsub =>
    not_lt.mpr ((Finset.card_le_card hsub).trans (hBad_le h₀)) hm_B
  obtain ⟨h₁, hh₁, hh₁_notBad⟩ := Finset.not_subset.mp hnot_sub
  refine ⟨ext0 h₀, ext0 h₁, ?_, ?_⟩
  · have hm0 : M' h₀ = m_B := (Finset.mem_filter.mp hh₀).2
    have hm1 : M' h₁ = m_B := (Finset.mem_filter.mp hh₁).2
    exact hm0.trans hm1.symm
  · have hr_not : #{ i : X_B | h₁ i = h₀ i } ≤ r := by
      by_contra hgt
      push Not at hgt
      exact hh₁_notBad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    have hcard_eq : (X_B.filter fun i => ext0 h₀ i = ext0 h₁ i).card =
        #{ i : X_B | h₁ i = h₀ i } := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).1⟩)
        (fun i hi => ?_) (fun i₁ _ i₂ _ h => congrArg Subtype.val h) (fun ⟨i, hiB⟩ hi => ?_)
      · have heq := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ext0,
          (Finset.mem_filter.mp hi).1, ↓reduceDIte] at heq ⊢
        exact heq.symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨i, Finset.mem_filter.mpr ⟨hiB, by simp [ext0, hiB, hi.symm]⟩, rfl⟩
    have hr_le_nz : (r : ℝ) ≤ (n : ℝ) * z := Nat.floor_le (by positivity)
    rw [hcard_eq]
    exact (by exact_mod_cast hr_not : ((#{ i : X_B | h₁ i = h₀ i } : ℕ) : ℝ) ≤ (r : ℝ)).trans
      hr_le_nz

/-- **Lemma 20** (`3SI`): there exist constants `t > 1`, `w ∈ (0, 1/4)`, and `c > 0` such that for
every `n ≥ 1`, any deterministic one-way 3-party protocol solving `3SI_{n,t,w}` requires at least
`c * n` bits of communication. -/
theorem lemma_20_threeSI_lower :
    ∃ t : ℕ, 1 < t ∧ ∃ w : ℝ, 0 < w ∧ w < 1 / 4 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {n C : ℕ} {Msg : Type*}, 1 ≤ n →
        ∀ p : DetOneWayProtocol 2 (threeSIInputs n t) Bool Msg,
          p.CommLE C → p.Solves (threeSIRel n t w) → c * (n : ℝ) ≤ (C : ℝ) := by
  classical
  let w : ℝ := 1 / 8
  have hw0 : (0 : ℝ) < w := by norm_num
  have hw1 : w < 1 / 4 := by norm_num
  obtain ⟨z, hz0, hzw, c₀, hc₀, h21⟩ := claim_21 hw0 hw1
  let k := Nat.ceil (2 / z)
  let t := 2 ^ k
  have ht2 : 2 ≤ t := by
    have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  let c₁ : ℝ := min (1 / 2) c₀
  have hc₁ : 0 < c₁ := lt_min (by norm_num) hc₀
  let N₀ : ℕ := Nat.ceil (4 / c₁)
  have hN₀ : 1 ≤ N₀ := Nat.ceil_pos.mpr (by positivity)
  let c : ℝ := min (c₁ / 4) (1 / (N₀ : ℝ))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨t, by omega, w, hw0, hw1, c, hc, fun {n C Msg} hn p hComm hSol => ?_⟩
  by_cases hC0 : C = 0
  · subst hC0
    obtain ⟨enc, henc⟩ := hComm
    have hconst : ∀ m₁ m₂ : Msg, m₁ = m₂ := fun m₁ m₂ =>
      henc (Subsingleton.elim (enc m₁) (enc m₂))
    let X_A : Finset (Fin n) := Finset.univ
    let X_B : Finset (Fin n) := Finset.univ
    let g_0 : Fin n → Fin t := fun _ => ⟨0, by omega⟩
    let g_1 : Fin n → Fin t := fun _ => ⟨1, by omega⟩
    let x₀ : ∀ i, threeSIInputs n t i :=
      Fin.cons X_A (Fin.cons (X_B, g_0) (Fin.cons (X_A ∩ X_B, g_0) fun i => i.elim0))
    let x₁ : ∀ i, threeSIInputs n t i :=
      Fin.cons X_A (Fin.cons (X_B, g_1) (Fin.cons (X_A ∩ X_B, g_0) fun i => i.elim0))
    have hcard_ge : (n : ℝ) * w ≤ ((X_A ∩ X_B).card : ℝ) := by
      simp only [X_A, X_B, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      dsimp only [w]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have hsol0 := (hSol x₀ rfl hcard_ge).1 (fun _ _ => rfl)
    have hsol1 := (hSol x₁ rfl hcard_ge).2 fun i _ h => by
      have hv : (g_1 i).val = (g_0 i).val := congrArg Fin.val h
      simp [g_1, g_0] at hv
    have heq_out : p.runFrom x₀ = p.runFrom x₁ := by
      have hm : p.step 1 (p.step 0 p.init (x₀ 0)) (x₀ 1) =
          p.step 1 (p.step 0 p.init (x₁ 0)) (x₁ 1) := hconst _ _
      change p.final (p.step 1 (p.step 0 p.init (x₀ 0)) (x₀ 1)) (x₀ 2) =
        p.final (p.step 1 (p.step 0 p.init (x₁ 0)) (x₁ 1)) (x₁ 2)
      rw [hm]
      rfl
    rw [hsol0, hsol1] at heq_out
    cases heq_out
  · have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (by omega : 1 ≤ C)
    by_cases hsmall : n ≤ N₀
    · calc c * (n : ℝ) ≤ (1 / (N₀ : ℝ)) * (N₀ : ℝ) := by
            have : (n : ℝ) ≤ N₀ := by exact_mod_cast hsmall
            exact mul_le_mul (min_le_right _ _) this (Nat.cast_nonneg n) (by positivity)
        _ = 1 := by field_simp
        _ ≤ (C : ℝ) := hC1
    · have hbig : N₀ < n := Nat.lt_of_not_le hsmall
      have h4_lt : 4 < c₁ * (n : ℝ) := by
        have hle1 : 4 / c₁ ≤ (N₀ : ℝ) := Nat.le_ceil _
        have hlt2 : (N₀ : ℝ) < (n : ℝ) := by exact_mod_cast hbig
        have h1 : 4 ≤ c₁ * (N₀ : ℝ) := by
          rw [mul_comm]
          exact (div_le_iff₀ hc₁).mp hle1
        linarith [mul_lt_mul_of_pos_left hlt2 hc₁]
      by_contra hlt_C
      push Not at hlt_C
      have hC_le_c : (C : ℝ) < c * (n : ℝ) := hlt_C
      have hc_le : c ≤ c₁ / 4 := min_le_left _ _
      have hC_lt_c0 : (C : ℝ) ≤ c₀ * (n : ℝ) - 3 := by
        have h1 : (C : ℝ) < (c₁ / 4) * (n : ℝ) := lt_of_lt_of_le hC_le_c
          (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg n))
        have hc1_le : c₁ ≤ c₀ := min_le_right _ _
        have h2 : c₁ * (n : ℝ) ≤ c₀ * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hc1_le (Nat.cast_nonneg n)
        linarith
      have hCn : C < n := by
        have : (C : ℝ) < (n : ℝ) := by
          have hc1_half : c₁ ≤ 1 / 2 := min_le_left _ _
          have h1 : (C : ℝ) < (c₁ / 4) * (n : ℝ) := lt_of_lt_of_le hC_le_c
            (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg n))
          nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
        exact_mod_cast this
      obtain ⟨enc, henc⟩ := hComm
      let f_A : Finset (Fin n) → Cslib.BitString C := fun X_A => enc (p.step 0 p.init X_A)
      obtain ⟨m_A_bits, X_B, hXB, h21_spec⟩ := h21 hn hC_lt_c0 f_A
      have : Nonempty Msg := ⟨p.step 0 p.init (∅ : Finset (Fin n))⟩
      let m_A : Msg := Function.invFun enc m_A_bits
      obtain ⟨ht_gt1, h22_all⟩ := claim_22 hn hw0 hz0 hzw hCn X_B hXB
      let M_B : (Fin n → Fin t) → Cslib.BitString C := fun g_B =>
        enc (p.step 1 m_A (X_B, g_B))
      obtain ⟨g_B, g_B', hMB_eq, hagree⟩ := h22_all M_B
      let X' : Finset (Fin n) := X_B.filter fun i => g_B i = g_B' i
      have hX'sub : X' ⊆ X_B := Finset.filter_subset _ _
      obtain ⟨X_A, hfA_eq, hXC_ge, hinter_empty⟩ := h21_spec X' hX'sub hagree
      have hmA_eq : p.step 0 p.init X_A = m_A := by
        have hleft : Function.invFun enc (enc (p.step 0 p.init X_A)) = p.step 0 p.init X_A :=
          Function.leftInverse_invFun henc (p.step 0 p.init X_A)
        change Function.invFun enc (f_A X_A) = p.step 0 p.init X_A at hleft
        rw [hfA_eq] at hleft
        exact hleft.symm
      let X_C : Finset (Fin n) := X_A ∩ X_B
      have hne_on_XC : ∀ i ∈ X_C, g_B i ≠ g_B' i := by
        intro i hi heq
        have hiA : i ∈ X_A := (Finset.mem_inter.mp hi).1
        have hiB : i ∈ X_B := (Finset.mem_inter.mp hi).2
        have hiX' : i ∈ X' := Finset.mem_filter.mpr ⟨hiB, heq⟩
        have hinter : i ∈ X_A ∩ X' := Finset.mem_inter.mpr ⟨hiA, hiX'⟩
        rw [hinter_empty] at hinter
        exact Finset.notMem_empty _ hinter
      let x₀ : ∀ i, threeSIInputs n t i :=
        Fin.cons X_A (Fin.cons (X_B, g_B) (Fin.cons (X_C, g_B) fun i => i.elim0))
      let x₁ : ∀ i, threeSIInputs n t i :=
        Fin.cons X_A (Fin.cons (X_B, g_B') (Fin.cons (X_C, g_B) fun i => i.elim0))
      have hsol0 : p.runFrom x₀ = true := (hSol x₀ rfl hXC_ge).1 (fun _ _ => rfl)
      have hsol1 : p.runFrom x₁ = false := (hSol x₁ rfl hXC_ge).2 fun i hi heq =>
        hne_on_XC i hi heq.symm
      have hstep1 : p.step 1 (p.step 0 p.init (x₀ 0)) (x₀ 1) =
          p.step 1 (p.step 0 p.init (x₁ 0)) (x₁ 1) := by
        change p.step 1 (p.step 0 p.init X_A) (X_B, g_B) =
          p.step 1 (p.step 0 p.init X_A) (X_B, g_B')
        rw [hmA_eq]
        exact henc hMB_eq
      have heq_out : p.runFrom x₀ = p.runFrom x₁ := by
        change p.final (p.step 1 (p.step 0 p.init (x₀ 0)) (x₀ 1)) (x₀ 2) =
          p.final (p.step 1 (p.step 0 p.init (x₁ 0)) (x₁ 1)) (x₁ 2)
        rw [hstep1]
        rfl
      rw [hsol0, hsol1] at heq_out
      cases heq_out

/-- **Lemma 20** (`ENE` deterministic lower bound): there exist constants `t > 1`, `w ∈ (0, 1/4)`,
and `c > 0` such that for every `n ≥ 1`, any deterministic one-way 3-party protocol solving
`ENE_{n,t,w}` requires at least `c * n` bits of communication. -/
theorem lemma_20_ene_lower :
    ∃ t : ℕ, 1 < t ∧ ∃ w : ℝ, 0 < w ∧ w < 1 / 4 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {n C : ℕ} {Msg : Type*}, 1 ≤ n →
        ∀ p : DetOneWayProtocol 2 (fun _ : Fin 3 => Fin n → Fin (t + 1)) Bool Msg,
          p.CommLE C → p.Solves (eneRel n t w) → c * (n : ℝ) ≤ (C : ℝ) := by
  obtain ⟨t, ht1, w, hw0, hw1, c, hc, h20⟩ := lemma_20_threeSI_lower
  refine ⟨t, ht1, w, hw0, hw1, c, hc, fun {n C Msg} hn p hComm hSol => ?_⟩
  let encA : Finset (Fin n) → Fin n → Fin (t + 1) := fun X_A i =>
    if i ∈ X_A then ⟨1, by omega⟩ else 0
  let encB : Finset (Fin n) × (Fin n → Fin t) → Fin n → Fin (t + 1) := fun (X_B, g_B) i =>
    if i ∈ X_B then ⟨(g_B i).val + 1, by omega⟩ else 0
  let q : DetOneWayProtocol 2 (threeSIInputs n t) Bool Msg :=
    { init := p.init
      step := fun i msg x => match i with
        | ⟨0, _⟩ => p.step 0 msg (encA x)
        | ⟨1, _⟩ => p.step 1 msg (encB x)
      final := fun msg x => p.final msg (encB x) }
  have hqSol : q.Solves (threeSIRel n t w) := by
    intro x hXC hcard
    let X_A : Finset (Fin n) := x 0
    let X_B : Finset (Fin n) := (x 1).1
    let g_B : Fin n → Fin t := (x 1).2
    let X_C : Finset (Fin n) := (x 2).1
    let g_C : Fin n → Fin t := (x 2).2
    let y : Fin 3 → Fin n → Fin (t + 1) := ![encA X_A, encB (x 1), encB (x 2)]
    have hy_run : q.runFrom x = p.runFrom y := by
      simp only [DetOneWayProtocol.runFrom_succ, DetOneWayProtocol.runFrom_zero, q]
      rfl
    have hI_eq : eneI n t (y 0) (y 1) = X_A ∩ X_B := by
      ext i
      rw [mem_eneI, Finset.mem_inter]
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, encA, encB, X_A, X_B]
      constructor
      · rintro ⟨ha, hb⟩
        constructor
        · by_contra hni; simp [hni] at ha
        · by_contra hni; simp [hni] at hb
      · rintro ⟨hiA, hiB⟩
        simp [hiA, hiB, Fin.ext_iff]
    have hnw_I : (n : ℝ) * w ≤ ((eneI n t (y 0) (y 1)).card : ℝ) := by
      rw [hI_eq, ← hXC]
      exact hcard
    have hpy := hSol y hnw_I
    have hout : ∀ i ∉ eneI n t (y 0) (y 1), y 2 i = 0 := by
      intro i hi
      rw [hI_eq, ← hXC] at hi
      simp [y, encB, show i ∉ (x 2).1 from hXC ▸ hi]
    rw [hy_run]
    refine ⟨fun hEq => hpy.1 ⟨fun i hi => ?_, hout⟩, fun hNe => hpy.2 ⟨fun i hi => ?_, hout⟩⟩
    · have hiC : i ∈ X_C := by rwa [hI_eq, ← hXC] at hi
      have hiB : i ∈ X_B := by
        have := hI_eq ▸ hi
        exact (Finset.mem_inter.mp this).2
      dsimp only [X_C, X_B] at hiC hiB
      simp [y, encB, hiC, hiB, hEq i hiC]
    · have hiC : i ∈ X_C := by rwa [hI_eq, ← hXC] at hi
      have hiB : i ∈ X_B := by
        have := hI_eq ▸ hi
        exact (Finset.mem_inter.mp this).2
      have hC_val : y 2 i = ⟨(g_C i).val + 1, by omega⟩ := by
        simp [y, encB, show i ∈ (x 2).1 from hiC, g_C]
      have hB_val : y 1 i = ⟨(g_B i).val + 1, by omega⟩ := by
        simp [y, encB, show i ∈ (x 1).1 from hiB, g_B]
      rw [hC_val, hB_val]
      refine ⟨Fin.mk.inj_iff.not.mpr (by simp), fun heq => hNe i hiC ?_⟩
      exact Fin.ext (by have := congrArg Fin.val heq; simp at this; exact this.symm)
  exact h20 hn q hComm hqSol

end Lemma18AndLemma20

end Papers.lipics_icalp_2026_87
