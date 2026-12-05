module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna De Lauri, Dan Fretwell, Jack Ye,
   "On smooth elements in arithmetic semigroups", arXiv:2609.29748,
   https://arxiv.org/abs/2609.29748. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.PrimeCounting
public import Papers.arxiv_2609_29748.Defs

import PaperLib.NumberTheory.SmoothNumbers.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Stieltjes Summation with the Dickman Weight

This module formalizes Lemma 3.6 (`lem:stieltjes`) of Giovanna De Lauri, Dan Fretwell, and Jack Ye,
*"On smooth elements in arithmetic semigroups"* (`arXiv:2609.29748`), under standard Lean axioms:
$$\sum_{\substack{p \in P \\ x^{1/\tilde{u}} < |p| \le x^{1/N}}}
  |p|^{-\delta} \rho\!\left(\frac{\log x}{\log |p|} - 1\right)
  = \int_N^{\tilde{u}} \frac{\rho(v - 1)}{v}\,\mathrm{d}v + O_N\!\left(\frac{1}{\log x}\right)$$
uniformly for $N < \tilde{u} \le N + 1$ and fixed integer $N \ge 2$ as $x \to \infty$.

## Main declarations

- `exists_abs_stieltjes_dickman_primeSum_sub_le`: uniform Stieltjes summation estimate with Dickman
  $\rho$ weight over $x^{1/\tilde{u}} < |p| \le x^{1/N}$

## Source correspondence

Corresponds to `arXiv:2609.29748` (Section 3.3, Lemma 3.6):
- Lemma 3.6: `exists_abs_stieltjes_dickman_primeSum_sub_le`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_29748

open Filter MeasureTheory NumberTheory Set intervalIntegral
open scoped Topology

section StieltjesEstimate

variable {G : Type*} [CommMonoid G]

private lemma continuous_dickmanRho : Continuous dickmanRho :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [Real.dist_eq] using abs_dickmanRho_sub_le x y).continuous

/-- Change of variables $v = \log x / \log t$:
$$\int_{x^{1/\tilde{u}}}^{x^{1/N}} \rho\!\left(\frac{\log x}{\log t} - 1\right)
  \frac{\mathrm{d}t}{t \log t} = \int_N^{\tilde{u}} \frac{\rho(v - 1)}{v}\,\mathrm{d}v.$$ -/
private lemma integral_dickmanRho_div_mul_log_eq {x u_tilde : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hu1 : (N : ℝ) < u_tilde) (hu2 : u_tilde ≤ (N : ℝ) + 1)
    (hx : (2 : ℝ) ^ ((N : ℝ) + 1) ≤ x) :
    (∫ t : ℝ in x ^ ((1 : ℝ) / u_tilde)..x ^ ((1 : ℝ) / (N : ℝ)),
      dickmanRho (Real.log x / Real.log t - 1) / (t * Real.log t)) =
      ∫ v : ℝ in (N : ℝ)..u_tilde, dickmanRho (v - 1) / v := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hu_pos : 0 < u_tilde := hN_pos.trans hu1
  have hx_ge2 : (2 : ℝ) ≤ x := by
    have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    rw [Real.rpow_one] at h1; linarith
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  let a : ℝ := x ^ ((1 : ℝ) / u_tilde)
  let b : ℝ := x ^ ((1 : ℝ) / (N : ℝ))
  have ha2 : 2 ≤ a := by
    have h2 : ((2 : ℝ) ^ ((N : ℝ) + 1)) ^ ((1 : ℝ) / u_tilde) ≤ a :=
      Real.rpow_le_rpow (by positivity) hx (by positivity)
    rw [← Real.rpow_mul zero_le_two] at h2
    have hexp : 1 ≤ ((N : ℝ) + 1) * ((1 : ℝ) / u_tilde) := by
      rw [mul_one_div, one_le_div hu_pos]; exact hu2
    exact ((Real.rpow_one 2).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)).trans h2
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le (by linarith)
    (one_div_le_one_div_of_le hN_pos hu1.le)
  have hva : Real.log x / Real.log a = u_tilde := by
    dsimp [a]; rw [Real.log_rpow hx_pos]; field_simp [hlogx.ne', hu_pos.ne']
  have hvb : Real.log x / Real.log b = (N : ℝ) := by
    dsimp [b]; rw [Real.log_rpow hx_pos]; field_simp [hlogx.ne', hN_pos.ne']
  let F : ℝ → ℝ := fun s ↦ ∫ v : ℝ in (N : ℝ)..s, dickmanRho (v - 1) / v
  have hF_deriv : ∀ s : ℝ, 1 ≤ s → HasDerivAt F (dickmanRho (s - 1) / s) s := by
    intro s hs
    have hcont : ContinuousOn (fun v : ℝ ↦ dickmanRho (v - 1) / v)
        (Set.Ioo 0 (max s (N : ℝ) + 1)) :=
      ((continuous_dickmanRho.comp (continuous_id.sub continuous_const)).continuousOn.div
        continuousOn_id fun v hv ↦ hv.1.ne')
    have hmem : s ∈ Set.Ioo (0 : ℝ) (max s (N : ℝ) + 1) :=
      ⟨by linarith, lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)⟩
    have hsub : Set.uIcc (N : ℝ) s ⊆ Set.Ioo 0 (max s (N : ℝ) + 1) := by
      intro v hv
      rw [Set.mem_uIcc] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith, h2.trans_lt (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))⟩
      · exact ⟨by linarith, h2.trans_lt (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))⟩
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont.mono hsub).intervalIntegrable
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo s hmem)
      (hcont.continuousAt (isOpen_Ioo.mem_nhds hmem))
  have hv_deriv : ∀ t : ℝ, 2 ≤ t →
      HasDerivAt (fun u : ℝ ↦ Real.log x / Real.log u)
        (-(Real.log x / (t * (Real.log t) ^ 2))) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    refine (((Real.hasDerivAt_log ht0).inv hlogt).const_mul (Real.log x)).congr_deriv ?_
    simp only [div_eq_mul_inv]
    field_simp [ht0, hlogt]
  have hG_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ -F (Real.log x / Real.log u))
        (dickmanRho (Real.log x / Real.log t - 1) / (t * Real.log t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht2 : 2 ≤ t := ha2.trans ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have hvt_ge1 : 1 ≤ Real.log x / Real.log t := by
      have hle : Real.log t ≤ Real.log b := Real.log_le_log (by linarith) ht.2
      have hN_le : (N : ℝ) ≤ Real.log x / Real.log t := by
        rw [← hvb]; exact div_le_div_of_nonneg_left hlogx.le hlogt_pos hle
      linarith
    have hcomp := ((hF_deriv (Real.log x / Real.log t) hvt_ge1).comp t (hv_deriv t ht2)).neg
    refine hcomp.congr_deriv ?_
    have hvt0 : Real.log x / Real.log t ≠ 0 := (zero_lt_one.trans_le hvt_ge1).ne'
    field_simp [ht0, hlogt_pos.ne', hlogx.ne']
  have hint_cont : ContinuousOn
      (fun t : ℝ ↦ dickmanRho (Real.log x / Real.log t - 1) / (t * Real.log t)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have hlog_cont : ContinuousOn Real.log (Set.Icc a b) :=
      Real.continuousOn_log.mono fun t ht ↦ (by linarith [ha2.trans ht.1] : t ≠ 0)
    have hlog_ne : ∀ t ∈ Set.Icc a b, Real.log t ≠ 0 :=
      fun t ht ↦ (Real.log_pos (by linarith [ha2.trans ht.1])).ne'
    refine ((continuous_dickmanRho.comp_continuousOn
      ((continuousOn_const.div hlog_cont hlog_ne).sub continuousOn_const)).div
      (continuousOn_id.mul hlog_cont) fun t ht ↦
      mul_ne_zero (by linarith [ha2.trans ht.1]) (hlog_ne t ht))
  rw [integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -F (Real.log x / Real.log u))
    hG_deriv hint_cont.intervalIntegrable, hvb, hva]
  simp [F]

/-- **Lemma 3.6 (`lem:stieltjes`)**: for every fixed integer `N ≥ 2`, uniformly for
`N < u_tilde ≤ N + 1` and `x ≥ 2 ^ (N + 1)`,
$$\left|\sum_{\substack{p \in P \\ x^{1/\tilde{u}} < |p| \le x^{1/N}}}
  |p|^{-\delta} \rho\!\left(\frac{\log x}{\log |p|} - 1\right)
  - \int_N^{\tilde{u}} \frac{\rho(v - 1)}{v}\,\mathrm{d}v\right| \le \frac{C}{\log x}.$$ -/
theorem exists_abs_stieltjes_dickman_primeSum_sub_le
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ x u_tilde : ℝ,
      (N : ℝ) < u_tilde → u_tilde ≤ (N : ℝ) + 1 →
      (2 : ℝ) ^ ((N : ℝ) + 1) ≤ x →
      |(∑ p ∈ A.primeFinset (x ^ ((1 : ℝ) / (N : ℝ))) with
          x ^ ((1 : ℝ) / u_tilde) < A.norm p,
        (A.norm p) ^ (-δ) * dickmanRho (Real.log x / Real.log (A.norm p) - 1)) -
        ∫ v : ℝ in (N : ℝ)..u_tilde, dickmanRho (v - 1) / v| ≤
      C / Real.log x := by
  classical
  obtain ⟨C_M, hCM0, hCM⟩ := h.exists_abs_primeSum_rpow_neg_sub_le
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  refine ⟨5 * C_M * ((N : ℝ) + 1) + 1, by positivity, fun x u_tilde hu1 hu2 hx ↦ ?_⟩
  have hu_pos : 0 < u_tilde := hN_pos.trans hu1
  have hx_ge2 : (2 : ℝ) ≤ x := by
    have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    rw [Real.rpow_one] at h1; linarith
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  let a : ℝ := x ^ ((1 : ℝ) / u_tilde)
  let b : ℝ := x ^ ((1 : ℝ) / (N : ℝ))
  have ha2 : 2 ≤ a := by
    have h2 : ((2 : ℝ) ^ ((N : ℝ) + 1)) ^ ((1 : ℝ) / u_tilde) ≤ a :=
      Real.rpow_le_rpow (by positivity) hx (by positivity)
    rw [← Real.rpow_mul zero_le_two] at h2
    have hexp : 1 ≤ ((N : ℝ) + 1) * ((1 : ℝ) / u_tilde) := by
      rw [mul_one_div, one_le_div hu_pos]; exact hu2
    exact ((Real.rpow_one 2).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)).trans h2
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le (by linarith)
    (one_div_le_one_div_of_le hN_pos hu1.le)
  let T : ℝ → ℝ := fun t ↦ ∑ p ∈ A.primeFinset t, (A.norm p) ^ (-δ)
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.log t) + A.mertensConstant δ
  let f : ℝ → ℝ := fun t ↦ dickmanRho (Real.log x / Real.log t - 1)
  let E : ℝ := C_M * ((N : ℝ) + 1) / Real.log x
  have hE0 : 0 ≤ E := by positivity
  have hTL : ∀ t ∈ Set.Icc a b, |T t - L t| ≤ E := by
    intro t ht
    have ht2 : 2 ≤ t := ha2.trans ht.1
    have hloga : 0 < Real.log a := Real.log_pos (by linarith)
    have hloga_eq : Real.log a = Real.log x / u_tilde := by
      dsimp [a]; rw [Real.log_rpow hx_pos]; ring
    calc |T t - L t| ≤ C_M / Real.log t := hCM t ht2
      _ ≤ C_M / Real.log a :=
          div_le_div_of_nonneg_left hCM0 hloga (Real.log_le_log (by linarith) ht.1)
      _ = C_M * u_tilde / Real.log x := by rw [hloga_eq]; field_simp [hlogx.ne', hu_pos.ne']
      _ ≤ E := by dsimp [E]; gcongr
  have hf_bounds : ∀ t ∈ Set.Icc a b, 0 ≤ f t ∧ f t ≤ 1 := fun t _ ↦
    ⟨dickmanRho_nonneg _, dickmanRho_le_one _⟩
  have hf_mono : MonotoneOn f (Set.Icc a b) := by
    intro t₁ ht₁ t₂ ht₂ ht12
    have ht₁2 : 2 ≤ t₁ := ha2.trans ht₁.1
    have hlog1 : 0 < Real.log t₁ := Real.log_pos (by linarith)
    refine antitone_dickmanRho ?_
    have hdiv : Real.log x / Real.log t₂ ≤ Real.log x / Real.log t₁ :=
      div_le_div_of_nonneg_left hlogx.le hlog1 (Real.log_le_log (by linarith) ht12)
    linarith
  -- Partition (a, b] at the sorted distinct prime norms in (a, b]
  let S_norms : Finset ℝ := (A.primeNormFinset b).filter fun t ↦ a < t
  have memb_le : ∀ s : S_norms, (s : ℝ) ≤ b := fun s ↦ by
    obtain ⟨p, _, hpb, hpeq⟩ := A.mem_primeNormFinset.mp (Finset.mem_filter.mp s.2).1
    exact hpeq ▸ hpb
  have memb_gt : ∀ s : S_norms, a < (s : ℝ) := fun s ↦ (Finset.mem_filter.mp s.2).2
  let m : ℕ := S_norms.card
  let emb : Fin m ≃o S_norms := S_norms.orderIsoOfFin rfl
  let tau : Fin (m + 2) → ℝ := fun i ↦
    if h0 : i.1 = 0 then a
    else if hm : i.1 ≤ m then (emb ⟨i.1 - 1, by omega⟩).1
    else b
  have htau0 : tau 0 = a := by simp [tau]
  have htaum1 : tau ⟨m + 1, by omega⟩ = b := by simp [tau]
  have htau_mono : Monotone tau := by
    intro i j hij
    dsimp [tau]
    split_ifs with hi0 him hj0 hjm hjm2
    · exact le_rfl
    · exact (memb_gt (emb ⟨j.1 - 1, by omega⟩)).le
    · exact hab
    · omega
    · exact emb.monotone (Fin.mk_le_mk.mpr (by omega))
    · exact memb_le (emb ⟨i.1 - 1, by omega⟩)
    · omega
    · omega
    · exact le_rfl
  have htau_mem : ∀ i : Fin (m + 2), tau i ∈ Set.Icc a b := fun i ↦
    ⟨htau0 ▸ htau_mono (Fin.zero_le i), htaum1 ▸ htau_mono (Fin.le_last i)⟩
  have htau_le_emb : ∀ (idx : Fin (m + 2)) (r : Fin m), idx.1 ≤ r.1 + 1 → tau idx ≤ (emb r).1 := by
    intro idx r hle
    have hr_lt : r.1 < m := r.isLt
    dsimp [tau]
    split_ifs with h0 hm
    · exact (memb_gt (emb r)).le
    · exact emb.monotone (Fin.mk_le_mk.mpr (by omega))
    · exfalso; omega
  have hemb_le_tau : ∀ (r : Fin m) (idx : Fin (m + 2)), r.1 + 1 ≤ idx.1 → (emb r).1 ≤ tau idx := by
    intro r idx hle
    dsimp [tau]
    split_ifs with h0 hm
    · exfalso; omega
    · exact emb.monotone (Fin.mk_le_mk.mpr (by omega))
    · exact memb_le (emb r)
  -- T is constant on [tau i.castSucc, tau i.succ)
  have hT_const : ∀ (i : Fin (m + 1)) {t : ℝ},
      tau i.castSucc ≤ t → t < tau i.succ → T t = T (tau i.castSucc) := by
    intro i t hlo hhi
    dsimp [T]
    congr 1
    ext p
    simp only [A.mem_primeFinset]
    refine ⟨fun ⟨hp, hpt⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hpi⟩ ↦ ⟨hp, hpi.trans hlo⟩⟩
    by_cases hpa : A.norm p ≤ a
    · exact hpa.trans (htau0 ▸ htau_mono (Fin.zero_le i.castSucc))
    · push Not at hpa
      have hb_ge : tau i.succ ≤ b := (htau_mono (Fin.le_last i.succ)).trans_eq htaum1
      have hpb : A.norm p ≤ b := (hpt.trans_lt hhi).le.trans hb_ge
      have hmemS : A.norm p ∈ S_norms :=
        Finset.mem_filter.mpr ⟨A.mem_primeNormFinset.mpr ⟨p, hp, hpb, rfl⟩, hpa⟩
      let k : Fin m := emb.symm ⟨A.norm p, hmemS⟩
      have hk_val : (emb k).1 = A.norm p :=
        congrArg Subtype.val (emb.apply_symm_apply ⟨A.norm p, hmemS⟩)
      have hlt_succ : (emb k).1 < tau i.succ := hk_val ▸ hpt.trans_lt hhi
      have hk_lt : k.1 < i.1 := by
        by_contra hge
        have hle_tau : tau i.succ ≤ (emb k).1 :=
          htau_le_emb i.succ k (by rw [Fin.val_succ]; omega)
        linarith
      rw [← hk_val]
      exact hemb_le_tau k i.castSucc (by rw [Fin.val_castSucc]; omega)
  -- Jumps of T at tau (k + 1) equal the fiber sum over |p| = emb k
  have hT_jump : ∀ k : Fin m,
      T (tau ⟨k.1 + 1, by omega⟩) - T (tau ⟨k.1, by omega⟩) =
        ∑ p ∈ A.primeNormFiber (emb k).1, (A.norm p) ^ (-δ) := by
    intro k
    let x_k : ℝ := (emb k).1
    have htau_k1 : tau ⟨k.1 + 1, by omega⟩ = x_k := by simp [tau, x_k]
    have hlt_k : tau ⟨k.1, by omega⟩ < x_k := by
      dsimp [tau, x_k]
      split_ifs with h0 hm
      · exact memb_gt (emb k)
      · exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · omega
    rw [htau_k1]
    have hpart : A.primeFinset x_k =
        A.primeFinset (tau ⟨k.1, by omega⟩) ∪ A.primeNormFiber x_k := by
      ext p
      simp only [Finset.mem_union, A.mem_primeFinset, A.mem_primeNormFiber]
      refine ⟨fun ⟨hp, hpx⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases lt_or_eq_of_le hpx with hlt | heq
        · refine Or.inl ⟨hp, ?_⟩
          by_contra hgt
          push Not at hgt
          have hmemS : A.norm p ∈ S_norms := Finset.mem_filter.mpr
            ⟨A.mem_primeNormFinset.mpr ⟨p, hp, hlt.le.trans (memb_le (emb k)), rfl⟩,
              (htau0 ▸ htau_mono (Fin.zero_le ⟨k.1, by omega⟩)).trans_lt hgt⟩
          let j : Fin m := emb.symm ⟨A.norm p, hmemS⟩
          have hj_val : (emb j).1 = A.norm p :=
            congrArg Subtype.val (emb.apply_symm_apply ⟨A.norm p, hmemS⟩)
          have hjk : j < k :=
            emb.strictMono.lt_iff_lt.mp (by change (emb j).1 < x_k; rw [hj_val]; exact hlt)
          have hle_tau : (emb j).1 ≤ tau ⟨k.1, by omega⟩ :=
            hemb_le_tau j ⟨k.1, by omega⟩ (by dsimp; exact Nat.succ_le_of_lt hjk)
          linarith
        · exact Or.inr ⟨hp, heq⟩
      · rcases h with ⟨hp, hple⟩ | ⟨hp, heq⟩
        · exact ⟨hp, hple.trans hlt_k.le⟩
        · exact ⟨hp, heq.le⟩
    have hdisj : Disjoint (A.primeFinset (tau ⟨k.1, by omega⟩)) (A.primeNormFiber x_k) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      linarith [(A.mem_primeFinset.mp hp1).2, (A.mem_primeNormFiber.mp hp2).2]
    dsimp [T]
    rw [hpart, Finset.sum_union hdisj, add_sub_cancel_left]
  -- Top interval [tau m, tau (m+1)] has T(b) = T(tau m)
  have hT_top : T b = T (tau ⟨m, by omega⟩) := by
    dsimp [T]
    congr 1
    ext p
    simp only [A.mem_primeFinset]
    refine ⟨fun ⟨hp, hpb⟩ ↦ ⟨hp, ?_⟩,
      fun ⟨hp, hpm⟩ ↦ ⟨hp, hpm.trans ((htau_mono (Fin.le_last ⟨m, by omega⟩)).trans_eq htaum1)⟩⟩
    by_cases hpa : A.norm p ≤ a
    · exact hpa.trans (htau0 ▸ htau_mono (Fin.zero_le ⟨m, by omega⟩))
    · push Not at hpa
      have hmemS : A.norm p ∈ S_norms :=
        Finset.mem_filter.mpr ⟨A.mem_primeNormFinset.mpr ⟨p, hp, hpb, rfl⟩, hpa⟩
      let k : Fin m := emb.symm ⟨A.norm p, hmemS⟩
      have hk_val : (emb k).1 = A.norm p :=
        congrArg Subtype.val (emb.apply_symm_apply ⟨A.norm p, hmemS⟩)
      have hk_lt : k.1 < m := k.isLt
      rw [← hk_val]
      exact hemb_le_tau k ⟨m, by omega⟩ (by dsimp; omega)
  -- Rewrite the prime sum over a < |p| ≤ b as ∑_{k : Fin m} (T(tau(k+1)) - T(tau k)) * f(tau(k+1))
  have hsum_primes : (∑ p ∈ A.primeFinset b with a < A.norm p, (A.norm p) ^ (-δ) * f (A.norm p)) =
      ∑ k : Fin m, (T (tau ⟨k.1 + 1, by omega⟩) - T (tau ⟨k.1, by omega⟩)) *
        f (tau ⟨k.1 + 1, by omega⟩) := by
    have hbiU : (A.primeFinset b).filter (fun p ↦ a < A.norm p) =
        S_norms.biUnion A.primeNormFiber := by
      ext p
      simp only [Finset.mem_filter, A.mem_primeFinset, Finset.mem_biUnion, S_norms,
        A.mem_primeNormFinset, A.mem_primeNormFiber]
      exact ⟨fun ⟨⟨hp, hpb⟩, hpa⟩ ↦ ⟨A.norm p, ⟨⟨p, hp, hpb, rfl⟩, hpa⟩, hp, rfl⟩,
        fun ⟨_, ⟨⟨_, _, hpb, hpeq'⟩, hpa⟩, hp, hpeq⟩ ↦
          ⟨⟨hp, hpeq ▸ hpeq'.symm ▸ hpb⟩, hpeq ▸ hpa⟩⟩
    have hdisj_S : (S_norms : Set ℝ).PairwiseDisjoint A.primeNormFiber := by
      intro t₁ _ t₂ _ hne
      change Disjoint (A.primeNormFiber t₁) (A.primeNormFiber t₂)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((A.mem_primeNormFiber.mp hp1).2.symm.trans (A.mem_primeNormFiber.mp hp2).2)
    rw [hbiU, Finset.sum_biUnion hdisj_S, ← Finset.sum_coe_sort S_norms, ← emb.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htau_k1 : tau ⟨k.1 + 1, by omega⟩ = (emb k).1 := by simp [tau]
    rw [hT_jump k, htau_k1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(A.mem_primeNormFiber.mp hp).2]
  -- Discrete summation by parts on Fin (m + 1)
  have hsum_by_parts : (∑ k : Fin m, (T (tau ⟨k.1 + 1, by omega⟩) - T (tau ⟨k.1, by omega⟩)) *
      f (tau ⟨k.1 + 1, by omega⟩)) =
      T b * f b - T a * f a -
        ∑ i : Fin (m + 1), T (tau i.castSucc) * (f (tau i.succ) - f (tau i.castSucc)) := by
    have htele : (∑ i : Fin (m + 1),
        (T (tau i.succ) * f (tau i.succ) - T (tau i.castSucc) * f (tau i.castSucc))) =
        T b * f b - T a * f a := by
      rw [Finset.sum_fin_eq_sum_range]
      have h1 := Finset.sum_range_sub (fun n : ℕ ↦
        if hn : n < m + 2 then T (tau ⟨n, hn⟩) * f (tau ⟨n, hn⟩) else 0) (m + 1)
      have h0_eq :
          (if h0 : (0 : ℕ) < m + 2 then T (tau ⟨0, h0⟩) * f (tau ⟨0, h0⟩) else 0) =
          T a * f a := by
        simp [htau0]
      have hm1_eq :
          (if hm1 : m + 1 < m + 2 then T (tau ⟨m + 1, hm1⟩) * f (tau ⟨m + 1, hm1⟩) else 0) =
          T b * f b := by
        simp [htaum1]
      rw [h0_eq, hm1_eq] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' : n < m + 1 := Finset.mem_range.mp hn
      simp [hn', Nat.lt_succ_of_lt hn']
    have hsplit_i : (∑ i : Fin (m + 1),
        (T (tau i.succ) * f (tau i.succ) - T (tau i.castSucc) * f (tau i.castSucc))) =
        (∑ i : Fin (m + 1), (T (tau i.succ) - T (tau i.castSucc)) * f (tau i.succ)) +
        (∑ i : Fin (m + 1), T (tau i.castSucc) * (f (tau i.succ) - f (tau i.castSucc))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have htop_zero : (∑ i : Fin (m + 1), (T (tau i.succ) - T (tau i.castSucc)) * f (tau i.succ)) =
        ∑ k : Fin m, (T (tau ⟨k.1 + 1, by omega⟩) - T (tau ⟨k.1, by omega⟩)) *
          f (tau ⟨k.1 + 1, by omega⟩) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (T (tau (Fin.last m).succ) - T (tau (Fin.last m).castSucc)) *
          f (tau (Fin.last m).succ) = 0 := by
        have h1 : tau (Fin.last m).succ = b := htaum1
        have h2 : tau (Fin.last m).castSucc = tau ⟨m, by omega⟩ := rfl
        rw [h1, h2, hT_top, sub_self, zero_mul]
      rw [hlast, add_zero]
      rfl
    linarith
  -- Step-function Riemann-Darboux comparison for ∫_a^b f(t) L'(t) dt
  have hL_deriv : ∀ t : ℝ, 2 ≤ t → HasDerivAt L (1 / (t * Real.log t)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    refine (((Real.hasDerivAt_log hlogt.ne').comp t
      (Real.hasDerivAt_log ht0)).add_const _).congr_deriv ?_
    field_simp [ht0, hlogt.ne']
  have hfL_int_sub : ∀ i : Fin (m + 1),
      IntervalIntegrable (fun t : ℝ ↦ f t * (1 / (t * Real.log t))) volume
        (tau i.castSucc) (tau i.succ) := by
    intro i
    have hle : tau i.castSucc ≤ tau i.succ := htau_mono (Fin.castSucc_le_succ i)
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    have hsub : Set.Icc (tau i.castSucc) (tau i.succ) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (htau_mem i.castSucc).1 (htau_mem i.succ).2
    have hf_cont : ContinuousOn f (Set.Icc a b) :=
      continuous_dickmanRho.comp_continuousOn
        ((continuousOn_const.div (Real.continuousOn_log.mono
          fun t ht ↦ (by linarith [ha2.trans ht.1] : t ≠ 0))
          fun t ht ↦ (Real.log_pos (by linarith [ha2.trans ht.1])).ne').sub continuousOn_const)
    refine (hf_cont.mono hsub).mul (continuousOn_const.div
      (continuousOn_id.mul (Real.continuousOn_log.mono
        fun t ht ↦ (by linarith [ha2.trans (hsub ht).1] : t ≠ 0)))
      fun t ht ↦ mul_ne_zero (by linarith [ha2.trans (hsub ht).1])
        (Real.log_pos (by linarith [ha2.trans (hsub ht).1])).ne')
  have hsub_bounds : ∀ i : Fin (m + 1),
      f (tau i.castSucc) * (L (tau i.succ) - L (tau i.castSucc)) ≤
        (∫ t : ℝ in tau i.castSucc..tau i.succ, f t * (1 / (t * Real.log t))) ∧
      (∫ t : ℝ in tau i.castSucc..tau i.succ, f t * (1 / (t * Real.log t))) ≤
        f (tau i.succ) * (L (tau i.succ) - L (tau i.castSucc)) := by
    intro i
    have hle : tau i.castSucc ≤ tau i.succ := htau_mono (Fin.castSucc_le_succ i)
    have hL_eval : (∫ t : ℝ in tau i.castSucc..tau i.succ, 1 / (t * Real.log t)) =
        L (tau i.succ) - L (tau i.castSucc) := by
      have hcontL' : ContinuousOn (fun t : ℝ ↦ 1 / (t * Real.log t))
          (Set.uIcc (tau i.castSucc) (tau i.succ)) := by
        rw [Set.uIcc_of_le hle]
        have hsub : Set.Icc (tau i.castSucc) (tau i.succ) ⊆ Set.Icc a b :=
          Set.Icc_subset_Icc (htau_mem i.castSucc).1 (htau_mem i.succ).2
        exact continuousOn_const.div (continuousOn_id.mul (Real.continuousOn_log.mono
          fun t ht ↦ (by linarith [ha2.trans (hsub ht).1] : t ≠ 0)))
          fun t ht ↦ mul_ne_zero (by linarith [ha2.trans (hsub ht).1])
            (Real.log_pos (by linarith [ha2.trans (hsub ht).1])).ne'
      exact integral_eq_sub_of_hasDerivAt (fun t ht ↦ hL_deriv t
        (ha2.trans ((htau_mem i.castSucc).1.trans (Set.uIcc_of_le hle ▸ ht).1)))
        hcontL'.intervalIntegrable
    have hL_int : IntervalIntegrable (fun t : ℝ ↦ 1 / (t * Real.log t)) volume
        (tau i.castSucc) (tau i.succ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      have hsub : Set.Icc (tau i.castSucc) (tau i.succ) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (htau_mem i.castSucc).1 (htau_mem i.succ).2
      exact continuousOn_const.div (continuousOn_id.mul (Real.continuousOn_log.mono
        fun t ht ↦ (by linarith [ha2.trans (hsub ht).1] : t ≠ 0)))
        fun t ht ↦ mul_ne_zero (by linarith [ha2.trans (hsub ht).1])
          (Real.log_pos (by linarith [ha2.trans (hsub ht).1])).ne'
    refine ⟨?_, ?_⟩
    · rw [← hL_eval, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hle (hL_int.const_mul _)
        (hfL_int_sub i) fun t ht ↦ ?_
      have ht_mem : t ∈ Set.Icc a b :=
        ⟨(htau_mem i.castSucc).1.trans ht.1, ht.2.trans (htau_mem i.succ).2⟩
      have hden_pos : 0 < 1 / (t * Real.log t) :=
        one_div_pos.mpr (mul_pos (by linarith [ha2.trans ht_mem.1])
          (Real.log_pos (by linarith [ha2.trans ht_mem.1])))
      exact mul_le_mul_of_nonneg_right (hf_mono (htau_mem i.castSucc) ht_mem ht.1) hden_pos.le
    · rw [← hL_eval, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hle (hfL_int_sub i)
        (hL_int.const_mul _) fun t ht ↦ ?_
      have ht_mem : t ∈ Set.Icc a b :=
        ⟨(htau_mem i.castSucc).1.trans ht.1, ht.2.trans (htau_mem i.succ).2⟩
      have hden_pos : 0 < 1 / (t * Real.log t) :=
        one_div_pos.mpr (mul_pos (by linarith [ha2.trans ht_mem.1])
          (Real.log_pos (by linarith [ha2.trans ht_mem.1])))
      exact mul_le_mul_of_nonneg_right (hf_mono ht_mem (htau_mem i.succ) ht.2) hden_pos.le
  -- Variation of L on [tau i.castSucc, tau i.succ] is at most 2 * E
  have hL_var : ∀ i : Fin (m + 1), 0 ≤ L (tau i.succ) - L (tau i.castSucc) ∧
      L (tau i.succ) - L (tau i.castSucc) ≤ 2 * E := by
    intro i
    have hle : tau i.castSucc ≤ tau i.succ := htau_mono (Fin.castSucc_le_succ i)
    have hL_mono : L (tau i.castSucc) ≤ L (tau i.succ) := by
      dsimp [L]
      have ha2' : 2 ≤ tau i.castSucc := ha2.trans (htau_mem i.castSucc).1
      have hlog1 : 0 < Real.log (tau i.castSucc) := Real.log_pos (by linarith)
      linarith [Real.log_le_log hlog1 (Real.log_le_log (by linarith) hle)]
    refine ⟨sub_nonneg.mpr hL_mono, ?_⟩
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, sub_self]; linarith
    · have hL_cont : ContinuousAt L (tau i.succ) := by
        have ha2' : 2 ≤ tau i.succ := ha2.trans (htau_mem i.succ).1
        have hlog_pos : 0 < Real.log (tau i.succ) := Real.log_pos (by linarith)
        exact ((Real.continuousAt_log hlog_pos.ne').comp (Real.continuousAt_log (by linarith))).add
          continuousAt_const
      have hev : ∀ᶠ t : ℝ in 𝓝[<] (tau i.succ), L t - L (tau i.castSucc) ≤ 2 * E := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
        have ht_mem : t ∈ Set.Icc a b := ⟨(htau_mem i.castSucc).1.trans ht.1.le,
          ht.2.le.trans (htau_mem i.succ).2⟩
        have hT_eq : T t = T (tau i.castSucc) := hT_const i ht.1.le ht.2
        have h1 : |T t - L t| ≤ E := hTL t ht_mem
        have h2 : |T (tau i.castSucc) - L (tau i.castSucc)| ≤ E := hTL _ (htau_mem i.castSucc)
        rw [hT_eq] at h1
        linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
      exact le_of_tendsto
        ((hL_cont.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds) hev
  -- Combine all bounds via intervalIntegral.sum_integral_adjacent_intervals
  have hint_total : (∫ t : ℝ in a..b, f t * (1 / (t * Real.log t))) =
      ∑ i : Fin (m + 1), ∫ t : ℝ in tau i.castSucc..tau i.succ, f t * (1 / (t * Real.log t)) := by
    rw [Finset.sum_fin_eq_sum_range]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t : ℝ ↦ f t * (1 / (t * Real.log t)))
      (a := fun k : ℕ ↦ if hk : k < m + 2 then tau ⟨k, hk⟩ else b) (n := m + 1)
      (fun k hk ↦ by
        have hk2 : k + 1 < m + 2 := by omega
        have hk1 : k < m + 2 := by omega
        simp only [hk1, hk2, ↓reduceDIte]
        exact hfL_int_sub ⟨k, hk⟩)
    have h0_eq : (if h0 : (0 : ℕ) < m + 2 then tau ⟨0, h0⟩ else b) = a := by simp [htau0]
    have hm1_eq : (if hm1 : m + 1 < m + 2 then tau ⟨m + 1, hm1⟩ else b) = b := by simp [htaum1]
    rw [h0_eq, hm1_eq] at hadj
    rw [← hadj]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < m + 1 := Finset.mem_range.mp hk
    split_ifs <;> first | omega | rfl
  have hL_tele : (∑ i : Fin (m + 1),
      (L (tau i.succ) * f (tau i.succ) - L (tau i.castSucc) * f (tau i.castSucc))) =
      L b * f b - L a * f a := by
    rw [Finset.sum_fin_eq_sum_range]
    have h1 := Finset.sum_range_sub (fun n : ℕ ↦
      if hn : n < m + 2 then L (tau ⟨n, hn⟩) * f (tau ⟨n, hn⟩) else 0) (m + 1)
    have h0_eq :
        (if h0 : (0 : ℕ) < m + 2 then L (tau ⟨0, h0⟩) * f (tau ⟨0, h0⟩) else 0) =
        L a * f a := by
      simp [htau0]
    have hm1_eq : (if hm1 : m + 1 < m + 2 then L (tau ⟨m + 1, hm1⟩) * f (tau ⟨m + 1, hm1⟩) else 0) =
        L b * f b := by
      simp [htaum1]
    rw [h0_eq, hm1_eq] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' : n < m + 1 := Finset.mem_range.mp hn
    simp [hn', Nat.lt_succ_of_lt hn']
  have hf_tele : (∑ i : Fin (m + 1), (f (tau i.succ) - f (tau i.castSucc))) = f b - f a := by
    rw [Finset.sum_fin_eq_sum_range]
    have h1 := Finset.sum_range_sub (fun n : ℕ ↦
      if hn : n < m + 2 then f (tau ⟨n, hn⟩) else 0) (m + 1)
    have h0_eq : (if h0 : (0 : ℕ) < m + 2 then f (tau ⟨0, h0⟩) else 0) = f a := by simp [htau0]
    have hm1_eq :
        (if hm1 : m + 1 < m + 2 then f (tau ⟨m + 1, hm1⟩) else 0) = f b := by
      simp [htaum1]
    rw [h0_eq, hm1_eq] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' : n < m + 1 := Finset.mem_range.mp hn
    simp [hn', Nat.lt_succ_of_lt hn']
  have hf_diff_nonneg : ∀ i : Fin (m + 1), 0 ≤ f (tau i.succ) - f (tau i.castSucc) := fun i ↦
    sub_nonneg.mpr (hf_mono (htau_mem i.castSucc) (htau_mem i.succ)
      (htau_mono (Fin.castSucc_le_succ i)))
  have hfb_sub_fa : f b - f a ≤ 1 := by
    linarith [(hf_bounds b ⟨hab, le_rfl⟩).2, (hf_bounds a ⟨le_rfl, hab⟩).1]
  have hsum_TL_err : |∑ i : Fin (m + 1),
      (T (tau i.castSucc) - L (tau i.castSucc)) * (f (tau i.succ) - f (tau i.castSucc))| ≤ E := by
    calc |∑ i : Fin (m + 1),
          (T (tau i.castSucc) - L (tau i.castSucc)) * (f (tau i.succ) - f (tau i.castSucc))|
        ≤ ∑ i : Fin (m + 1),
            |(T (tau i.castSucc) - L (tau i.castSucc)) * (f (tau i.succ) - f (tau i.castSucc))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (m + 1), E * (f (tau i.succ) - f (tau i.castSucc)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hf_diff_nonneg i)]
          exact mul_le_mul_of_nonneg_right (hTL _ (htau_mem i.castSucc)) (hf_diff_nonneg i)
      _ = E * (f b - f a) := by rw [← Finset.mul_sum, hf_tele]
      _ ≤ E * 1 := mul_le_mul_of_nonneg_left hfb_sub_fa hE0
      _ = E := mul_one E
  have hsum_riem_err : |∑ i : Fin (m + 1),
      (f (tau i.succ) * (L (tau i.succ) - L (tau i.castSucc)) -
        ∫ t : ℝ in tau i.castSucc..tau i.succ, f t * (1 / (t * Real.log t)))| ≤ 2 * E := by
    have hterm_nonneg : ∀ i : Fin (m + 1),
        0 ≤ f (tau i.succ) * (L (tau i.succ) - L (tau i.castSucc)) -
          ∫ t : ℝ in tau i.castSucc..tau i.succ, f t * (1 / (t * Real.log t)) := fun i ↦
      sub_nonneg.mpr (hsub_bounds i).2
    calc |∑ i : Fin (m + 1),
          (f (tau i.succ) * (L (tau i.succ) - L (tau i.castSucc)) -
            ∫ t : ℝ in tau i.castSucc..tau i.succ, f t * (1 / (t * Real.log t)))|
        = ∑ i : Fin (m + 1),
            (f (tau i.succ) * (L (tau i.succ) - L (tau i.castSucc)) -
              ∫ t : ℝ in tau i.castSucc..tau i.succ, f t * (1 / (t * Real.log t))) :=
          abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hterm_nonneg i)
      _ ≤ ∑ i : Fin (m + 1), (2 * E) * (f (tau i.succ) - f (tau i.castSucc)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : f (tau i.succ) * (L (tau i.succ) - L (tau i.castSucc)) -
              ∫ t : ℝ in tau i.castSucc..tau i.succ, f t * (1 / (t * Real.log t)) ≤
              (f (tau i.succ) - f (tau i.castSucc)) * (L (tau i.succ) - L (tau i.castSucc)) := by
            linarith [(hsub_bounds i).1]
          exact h1.trans (by
            rw [mul_comm (2 * E)]
            exact mul_le_mul_of_nonneg_left (hL_var i).2 (hf_diff_nonneg i))
      _ = (2 * E) * (f b - f a) := by rw [← Finset.mul_sum, hf_tele]
      _ ≤ (2 * E) * 1 := mul_le_mul_of_nonneg_left hfb_sub_fa (by linarith)
      _ = 2 * E := mul_one _
  have hTb_err : |(T b - L b) * f b| ≤ E := by
    rw [abs_mul, abs_of_nonneg (hf_bounds b ⟨hab, le_rfl⟩).1]
    exact (mul_le_mul_of_nonneg_right (hTL b ⟨hab, le_rfl⟩)
      (hf_bounds b ⟨hab, le_rfl⟩).1).trans
      ((mul_le_mul_of_nonneg_left (hf_bounds b ⟨hab, le_rfl⟩).2 hE0).trans_eq (mul_one E))
  have hTa_err : |(T a - L a) * f a| ≤ E := by
    rw [abs_mul, abs_of_nonneg (hf_bounds a ⟨le_rfl, hab⟩).1]
    exact (mul_le_mul_of_nonneg_right (hTL a ⟨le_rfl, hab⟩)
      (hf_bounds a ⟨le_rfl, hab⟩).1).trans
      ((mul_le_mul_of_nonneg_left (hf_bounds a ⟨le_rfl, hab⟩).2 hE0).trans_eq (mul_one E))
  have hid_diff : (∑ p ∈ A.primeFinset b with a < A.norm p, (A.norm p) ^ (-δ) * f (A.norm p)) -
      (∫ t : ℝ in a..b, f t * (1 / (t * Real.log t))) =
      (T b - L b) * f b - (T a - L a) * f a -
        (∑ i : Fin (m + 1),
          (T (tau i.castSucc) - L (tau i.castSucc)) * (f (tau i.succ) - f (tau i.castSucc))) +
        (∑ i : Fin (m + 1),
          (f (tau i.succ) * (L (tau i.succ) - L (tau i.castSucc)) -
            ∫ t : ℝ in tau i.castSucc..tau i.succ, f t * (1 / (t * Real.log t)))) := by
    rw [hsum_primes, hsum_by_parts, hint_total]
    have hzero : L b * f b - L a * f a -
        (∑ i : Fin (m + 1),
          (L (tau i.succ) * f (tau i.succ) - L (tau i.castSucc) * f (tau i.castSucc))) = 0 :=
      sub_eq_zero.mpr hL_tele.symm
    have hsum1 : (∑ i : Fin (m + 1),
        (T (tau i.castSucc) - L (tau i.castSucc)) * (f (tau i.succ) - f (tau i.castSucc))) =
        (∑ i : Fin (m + 1), T (tau i.castSucc) * (f (tau i.succ) - f (tau i.castSucc))) -
        (∑ i : Fin (m + 1), L (tau i.castSucc) * (f (tau i.succ) - f (tau i.castSucc))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 : (∑ i : Fin (m + 1),
        (f (tau i.succ) * (L (tau i.succ) - L (tau i.castSucc)) -
          ∫ t : ℝ in tau i.castSucc..tau i.succ, f t * (1 / (t * Real.log t)))) =
        (∑ i : Fin (m + 1), f (tau i.succ) * (L (tau i.succ) - L (tau i.castSucc))) -
        (∑ i : Fin (m + 1),
          ∫ t : ℝ in tau i.castSucc..tau i.succ, f t * (1 / (t * Real.log t))) :=
      Finset.sum_sub_distrib _ _
    have hsum3 : (∑ i : Fin (m + 1),
        (L (tau i.succ) * f (tau i.succ) - L (tau i.castSucc) * f (tau i.castSucc))) =
        (∑ i : Fin (m + 1), f (tau i.succ) * (L (tau i.succ) - L (tau i.castSucc))) +
        (∑ i : Fin (m + 1), L (tau i.castSucc) * (f (tau i.succ) - f (tau i.castSucc))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum1, hsum2]
    rw [hsum3] at hzero
    dsimp [L] at hzero ⊢
    linear_combination hzero
  have h5E : 5 * E ≤ (5 * C_M * ((N : ℝ) + 1) + 1) / Real.log x := by
    dsimp [E]
    have h5eq : 5 * (C_M * ((N : ℝ) + 1) / Real.log x) =
        (5 * C_M * ((N : ℝ) + 1)) / Real.log x := by ring
    rw [h5eq, div_le_div_iff_of_pos_right hlogx]
    linarith
  have hgoal : |(∑ p ∈ A.primeFinset b with a < A.norm p, (A.norm p) ^ (-δ) * f (A.norm p)) -
      (∫ t : ℝ in a..b, f t * (1 / (t * Real.log t)))| ≤
      (5 * C_M * ((N : ℝ) + 1) + 1) / Real.log x := by
    rw [hid_diff]
    have htri1 := abs_add_le
      ((T b - L b) * f b - (T a - L a) * f a -
        ∑ i : Fin (m + 1),
          (T (tau i.castSucc) - L (tau i.castSucc)) * (f (tau i.succ) - f (tau i.castSucc)))
      (∑ i : Fin (m + 1),
        (f (tau i.succ) * (L (tau i.succ) - L (tau i.castSucc)) -
          ∫ t : ℝ in tau i.castSucc..tau i.succ, f t * (1 / (t * Real.log t))))
    have htri2 := abs_sub ((T b - L b) * f b - (T a - L a) * f a)
      (∑ i : Fin (m + 1),
        (T (tau i.castSucc) - L (tau i.castSucc)) * (f (tau i.succ) - f (tau i.castSucc)))
    have htri3 := abs_sub ((T b - L b) * f b) ((T a - L a) * f a)
    linarith
  have heq_int : (∫ t : ℝ in a..b, f t * (1 / (t * Real.log t))) =
      ∫ v : ℝ in (N : ℝ)..u_tilde, dickmanRho (v - 1) / v := by
    have hrew : (∫ t : ℝ in a..b, f t * (1 / (t * Real.log t))) =
        ∫ t : ℝ in a..b, dickmanRho (Real.log x / Real.log t - 1) / (t * Real.log t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [f]; ring
    rw [hrew]
    exact integral_dickmanRho_div_mul_log_eq hN hu1 hu2 hx
  simpa only [a, b, f, heq_int] using hgoal

end StieltjesEstimate

end Papers.arxiv_2609_29748
