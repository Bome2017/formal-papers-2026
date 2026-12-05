module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Karakas, Osama Hanna, Lin F. Yang,
   Christina Fragouli, "Best-Arm Identification with Noisy Actuation", arXiv:2604.02255 (v1),
   https://arxiv.org/abs/2604.02255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02255.ChannelZeroError
public import Papers.arxiv_2604_02255.BanditChannel
public import Papers.arxiv_2604_02255.MeasurableTraces

/-!
# Scheme 1: Zero-Error Block-Update Wrapper

This module formalizes Section 4.1 and Appendix A of
Merve Karakas, Osama Hanna, Lin F. Yang, and Christina Fragouli,
*"Best-Arm Identification with Noisy Actuation"*, `arXiv:2604.02255v1`:

1. **Zero-error block-update wrapper** (`blockUpdateProtocol`, Proposition 2, and Corollary 1):
given a length-`n_u` zero-error update
   code for all `K` arms where the agent executes the decoded arm on the last slot of each
   block, simulating any `δ`-correct clean BAI algorithm `A` yields a `δ`-correct actuation
   protocol with physical stopping time `τ = n_u · τ_clean` almost surely.
2. **Typewriter anchors on $C_5$ and $C_6$** (`typewriter_five_six_update_wrapper`, Corollary
2): both $C_5$ and $C_6$ admit length-`2` zero-error arm
   update codes (`n^*(5) = n^*(6) = 2`), yielding `τ ≤ 2 · τ_clean` for every `ε ∈ (0, 1)`.

## Main definitions and theorems

* `blockCleanHistory`, `blockEndRewards`, `blockUpdateProtocol`,
  `isMeasurableProtocol_blockUpdateProtocol`
* `blockCleanOmega`, `map_blockCleanOmega`, `blockUpdateProtocol_stopTime_and_estimate`,
  `isDeltaCorrectActuation_blockUpdateProtocol`, `blockUpdateProtocol_stopTime_le_of_le`
* `typewriter_five_six_update_wrapper`

## Formalization Notes

None in the Section 4.1 and Appendix A statements formalized in this module.
-/

@[expose] public section

open scoped Finset BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set InformationTheory SimpleGraph

namespace Papers.arxiv_2604_02255

/-! ### 1. Scheme 1: Zero-Error Block-Update Wrapper (Proposition 2 & Corollary 1) -/

section Scheme1BlockUpdate

/-- Reconstruct the exact virtual clean history of length `i` for clean algorithm `alg` on seed `u`
given block-end rewards `rEnd : Fin i → ℝ`. -/
def blockCleanHistory {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U) :
    ∀ i : ℕ, (Fin i → ℝ) → Fin i → Fin K × ℝ
  | 0, _ => Fin.elim0
  | i + 1, rEnd =>
    let hPrev := blockCleanHistory alg u i (fun j : Fin i ↦ rEnd j.castSucc)
    Fin.snoc hPrev (Sum.elim id id (alg.decide i u hPrev), rEnd (Fin.last i))

private lemma measurableSingletonClass_sum_fin (K : ℕ) :
    MeasurableSingletonClass (Fin K ⊕ Fin K) := by
  refine ⟨fun x ↦ ?_⟩
  rw [measurableSet_sum_iff]
  constructor <;> simp

/-- Measurability of `blockCleanHistory alg` in `(u, rEnd)`. -/
lemma measurable_blockCleanHistory {K : ℕ} {U : Type*} [MeasurableSpace U]
    {alg : CleanBAIAlgorithm K U} (halg : IsMeasurableCleanAlg alg) (i : ℕ) :
    Measurable (fun p : U × (Fin i → ℝ) ↦ blockCleanHistory alg p.1 i p.2) := by
  have := measurableSingletonClass_sum_fin K
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have hprev_meas : Measurable (fun p : U × (Fin (i + 1) → ℝ) ↦
        blockCleanHistory alg p.1 i (fun j : Fin i ↦ p.2 j.castSucc)) :=
      ih.comp (measurable_fst.prodMk
        (Measurable.of_eval fun j ↦ (measurable_pi_apply j.castSucc).comp measurable_snd))
    have ha_meas : Measurable (fun p : U × (Fin (i + 1) → ℝ) ↦
        Sum.elim id id (alg.decide i p.1
          (blockCleanHistory alg p.1 i (fun j : Fin i ↦ p.2 j.castSucc)))) :=
      (measurable_of_fintype_domain (Sum.elim id id)).comp
        ((halg i).comp (measurable_fst.prodMk hprev_meas))
    exact (measurable_snoc_history i).comp
      (hprev_meas.prodMk (ha_meas.prodMk ((measurable_pi_apply (Fin.last i)).comp measurable_snd)))

/-- Block-end reward vector of length `t / nu` extracted from physical history `h` of length `t`. -/
def blockEndRewards {K : ℕ} (nu : ℕ) (hnu : 0 < nu) {t : ℕ}
    (h : Fin t → Fin K × ℝ) : Fin (t / nu) → ℝ :=
  fun j : Fin (t / nu) ↦
    have hj : j.val * nu + (nu - 1) < t := by
      have h1 : (j.val + 1) * nu ≤ (t / nu) * nu :=
        Nat.mul_le_mul_right nu (Nat.succ_le_of_lt j.isLt)
      have h2 : (t / nu) * nu ≤ t := Nat.div_mul_le_self t nu
      have h3 : j.val * nu + (nu - 1) < (j.val + 1) * nu := by
        rw [Nat.add_mul, one_mul]
        omega
      exact lt_of_lt_of_le h3 (le_trans h1 h2)
    (h ⟨j.val * nu + (nu - 1), hj⟩).2

/-- Measurability of `blockEndRewards nu hnu`. -/
lemma measurable_blockEndRewards {K : ℕ} (nu : ℕ) (hnu : 0 < nu) (t : ℕ) :
    Measurable (blockEndRewards (K := K) nu hnu (t := t)) :=
  Measurable.of_eval fun _ ↦ measurable_snd.comp (measurable_pi_apply _)

/-- Scheme 1 zero-error block-update actuation wrapper:
partitions physical time into blocks of length `nu`, encodes each virtual arm request using
`code : BlockCode (Fin K) (Fin K) nu (Fin K)`, executes the decoded arm on the last slot of each
block, and feeds only block-end rewards back to the virtual clean algorithm `alg`. -/
def blockUpdateProtocol {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (nu : ℕ) (hnu : 0 < nu)
    (code : BlockCode (Fin K) (Fin K) nu (Fin K)) (aDefault : Fin K) :
    ActuationProtocol K U where
  learner t u h :=
    Sum.elim (fun a ↦ Sum.inl (code.enc a ⟨t % nu, Nat.mod_lt t hnu⟩)) Sum.inr
      (alg.decide (t / nu) u (blockCleanHistory alg u (t / nu) (blockEndRewards nu hnu h)))
  agent t y :=
    if hlast : (t + 1) % nu = 0 then
      let yBlk : Fin nu → Fin K := fun s ↦
        have hs : (t / nu) * nu + s.val < t + 1 := by
          have hmul_le : ((t + 1) / nu) * nu = t + 1 :=
            Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hlast)
          have hdiv_lt : t / nu < (t + 1) / nu := by
            rw [← Nat.mul_lt_mul_right hnu]
            have h1 := Nat.div_add_mod t nu
            rw [Nat.mul_comm] at h1
            omega
          have hstep_le : (t / nu + 1) * nu ≤ ((t + 1) / nu) * nu :=
            Nat.mul_le_mul_right nu (Nat.succ_le_of_lt hdiv_lt)
          rw [Nat.add_mul, one_mul] at hstep_le
          omega
        y ⟨(t / nu) * nu + s.val, hs⟩
      code.dec yBlk
    else aDefault

/-- `blockUpdateProtocol` is measurable whenever `alg` is measurable. -/
lemma isMeasurableProtocol_blockUpdateProtocol {K : ℕ} {U : Type*} [MeasurableSpace U]
    {alg : CleanBAIAlgorithm K U} (halg : IsMeasurableCleanAlg alg) (nu : ℕ) (hnu : 0 < nu)
    (code : BlockCode (Fin K) (Fin K) nu (Fin K)) (aDefault : Fin K) :
    IsMeasurableProtocol (blockUpdateProtocol alg nu hnu code aDefault) := by
  have := measurableSingletonClass_sum_fin K
  intro t
  let i := t / nu
  let r : Fin nu := ⟨t % nu, Nat.mod_lt t hnu⟩
  let post : Sum (Fin K) (Fin K) → Sum (Fin K) (Fin K) :=
    Sum.elim (fun a ↦ Sum.inl (code.enc a r)) Sum.inr
  have hvirt : Measurable (fun q : U × (Fin t → Fin K × ℝ) ↦
      blockCleanHistory alg q.1 i (blockEndRewards nu hnu q.2)) :=
    (measurable_blockCleanHistory halg i).comp
      (measurable_fst.prodMk ((measurable_blockEndRewards nu hnu t).comp measurable_snd))
  exact (measurable_of_fintype_domain post).comp
    ((halg i).comp (measurable_fst.prodMk hvirt))

/-- Deterministic coupling map extracting the block-end reward table `(ω (i * nu + (nu - 1))).2`
for each virtual round `i : ℕ`. -/
def blockCleanOmega {K : ℕ} (nu : ℕ) (ω : ActuationOmega K) : CleanOmega K :=
  fun i ↦ (ω (i * nu + (nu - 1))).2

/-- Under `actuationMeasure W B`, the block-end reward sequence `blockCleanOmega nu` has the
exact law `cleanMeasure B`. -/
lemma map_blockCleanOmega {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    {B : BanditInstance K} (hB : IsProbBandit B) (nu : ℕ) (hnu : 0 < nu) :
    (actuationMeasure W B).map (blockCleanOmega nu) = cleanMeasure B := by
  have : ∀ a : Fin K, IsProbabilityMeasure (B.rewardMeasure a) := hB
  have : IsProbabilityMeasure (stepMeasure W B) := isProbabilityMeasure_stepMeasure W hB
  let subseq : ℕ → ℕ := fun i ↦ i * nu + (nu - 1)
  have hmono : StrictMono subseq := by
    intro i j hij
    dsimp only [subseq]
    nlinarith
  have hcomp : blockCleanOmega (K := K) nu =
      (fun ω' : ℕ → (Fin K → ℝ) ↦ fun i ↦ ω' (subseq i)) ∘
        (fun ω : ActuationOmega K ↦ fun t ↦ (ω t).2) := rfl
  have hmeas_snd : Measurable (fun ω : ActuationOmega K ↦ fun t ↦ (ω t).2) :=
    Measurable.of_eval fun t ↦ measurable_snd.comp (measurable_pi_apply t)
  have hmeas_sub : Measurable (fun ω' : ℕ → (Fin K → ℝ) ↦ fun i ↦ ω' (subseq i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (subseq i)
  have hmap_snd : (actuationMeasure W B).map (fun ω : ActuationOmega K ↦ fun t ↦ (ω t).2) =
      cleanMeasure B := by
    have hstep_snd : (stepMeasure W B).map Prod.snd = Measure.pi B.rewardMeasure := by
      rw [stepMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
    rw [actuationMeasure_def, cleanMeasure_def,
      Measure.infinitePi_map_pi (fun _ : ℕ ↦ stepMeasure W B) (fun _ ↦ measurable_snd)]
    simp only [hstep_snd]
  have hadapt : ∀ (s n : ℕ), DependsOnlyOnPrefix n (fun _ : CleanOmega K ↦ subseq s = n) := by
    intro s n
    by_cases hsn : subseq s = n
    · exact ⟨Set.univ, MeasurableSet.univ, by ext; simp [hsn]⟩
    · exact ⟨∅, MeasurableSet.empty, by ext; simp [hsn]⟩
  rw [hcomp, ← Measure.map_map hmeas_sub hmeas_snd, hmap_snd, cleanMeasure_def,
    (measurePreserving_subseq_infinitePi (Measure.pi B.rewardMeasure)
      (fun s _ ↦ subseq s) (fun _ ↦ hmono) hadapt).map_eq]

private lemma actuationTrace_cast {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) {t₁ t₂ : ℕ} (ht : t₁ = t₂)
    {h1 : Fin t₁ → Fin K × ℝ} {y1 : Fin t₁ → Fin K}
    (htr : actuationTrace P u ω t₁ = some (h1, y1)) :
    actuationTrace P u ω t₂ = some (ht ▸ h1, ht ▸ y1) := by
  subst ht
  exact htr

private lemma fin_cast_apply {α : Type*} {n m : ℕ} (h : n = m) (f : Fin n → α)
    (idx : ℕ) (hidx : idx < m) :
    (h ▸ f) ⟨idx, hidx⟩ = f ⟨idx, h ▸ hidx⟩ := by
  subst h
  rfl

private lemma blockUpdate_learner_eq_of_div {K : ℕ} {U : Type*}
    (alg : CleanBAIAlgorithm K U) (nu : ℕ) (hnu : 0 < nu)
    (code : BlockCode (Fin K) (Fin K) nu (Fin K)) (aDefault : Fin K)
    {t i : ℕ} (hdiv : t / nu = i) (u : U) (h : Fin t → Fin K × ℝ)
    {hCln : Fin i → Fin K × ℝ}
    (hvirt : blockCleanHistory alg u i (hdiv ▸ blockEndRewards nu hnu h) = hCln) :
    (blockUpdateProtocol alg nu hnu code aDefault).learner t u h =
      Sum.elim (fun a ↦ Sum.inl (code.enc a ⟨t % nu, Nat.mod_lt t hnu⟩)) Sum.inr
        (alg.decide i u hCln) := by
  subst hdiv
  dsimp only [blockUpdateProtocol] at hvirt ⊢
  rw [hvirt]

private lemma blockUpdate_trace_invariant {K : ℕ} {U : Type*}
    (W : DiscreteChannel (Fin K) (Fin K)) (alg : CleanBAIAlgorithm K U) (nu : ℕ) (hnu : 0 < nu)
    (code : BlockCode (Fin K) (Fin K) nu (Fin K)) (hcode : IsZeroErrorCode W code)
    (aDefault : Fin K) (u : U) {ω : ActuationOmega K} (hω : InOutputSupportOmega W ω) (i : ℕ) :
    match cleanTrace alg u (blockCleanOmega nu ω) i with
    | none => actuationTrace (blockUpdateProtocol alg nu hnu code aDefault) u ω (i * nu) = none
    | some hCln =>
      ∃ (hAct : Fin (i * nu) → Fin K × ℝ) (yAct : Fin (i * nu) → Fin K),
        actuationTrace (blockUpdateProtocol alg nu hnu code aDefault) u ω (i * nu) =
          some (hAct, yAct) ∧
        blockCleanHistory alg u i
          ((Nat.mul_div_left i hnu) ▸ blockEndRewards nu hnu hAct) = hCln := by
  let P := blockUpdateProtocol alg nu hnu code aDefault
  let ωCln := blockCleanOmega nu ω
  induction i with
  | zero =>
    rw [cleanTrace_zero]
    dsimp only
    refine ⟨(Nat.zero_mul nu).symm ▸ Fin.elim0, (Nat.zero_mul nu).symm ▸ Fin.elim0,
      actuationTrace_cast P u ω (Nat.zero_mul nu).symm rfl, ?_⟩
    funext j
    exact Fin.elim0 (Nat.zero_mul nu ▸ j)
  | succ i ih =>
    rw [cleanTrace_succ]
    cases htr_cln : cleanTrace alg u ωCln i with
    | none =>
      rw [htr_cln] at ih
      dsimp only
      have hle : i * nu ≤ (i + 1) * nu := Nat.mul_le_mul_right nu (Nat.le_succ i)
      exact actuationTrace_none_of_le P u ω hle ih
    | some hCln =>
      rw [htr_cln] at ih
      obtain ⟨hAct, yAct, htr_act, hvirt⟩ := ih
      dsimp only
      cases hdec : alg.decide i u hCln with
      | inr aHat =>
        dsimp only
        have hnone_succ : actuationTrace P u ω (i * nu + 1) = none := by
          have hlrn0 := blockUpdate_learner_eq_of_div alg nu hnu code aDefault
            (Nat.mul_div_left i hnu) u hAct hvirt
          rw [hdec] at hlrn0
          rw [actuationTrace_succ, htr_act]
          dsimp only
          exact hlrn0 ▸ rfl
        have hle : i * nu + 1 ≤ (i + 1) * nu := by
          rw [Nat.add_mul, one_mul]
          omega
        exact actuationTrace_none_of_le P u ω hle hnone_succ
      | inl a =>
        dsimp only
        have hstep : ∀ (r : ℕ) (hr : r ≤ nu),
            ∃ (hR : Fin (i * nu + r) → Fin K × ℝ) (yR : Fin (i * nu + r) → Fin K),
              actuationTrace P u ω (i * nu + r) = some (hR, yR) ∧
              (∀ j : Fin (i * nu),
                hR ⟨j.val, by omega⟩ = hAct j ∧ yR ⟨j.val, by omega⟩ = yAct j) ∧
              (∀ s : Fin r,
                yR ⟨i * nu + s.val, by omega⟩ =
                  (ω (i * nu + s.val)).1 (code.enc a ⟨s.val, by omega⟩)) := by
          intro r hr
          induction r with
          | zero =>
            refine ⟨hAct, yAct, htr_act, ?_, ?_⟩
            · intro j; exact ⟨rfl, rfl⟩
            · intro s; exact Fin.elim0 s
          | succ r ihr =>
            obtain ⟨hR, yR, htr_R, hpref_R, hy_R⟩ := ihr (Nat.le_of_succ_le hr)
            have hdiv_r : (i * nu + r) / nu = i := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnu, Nat.div_eq_of_lt hr, Nat.zero_add]
            have hmod_r : (i * nu + r) % nu = r := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
            have hrew_r : hdiv_r ▸ blockEndRewards nu hnu hR =
                (Nat.mul_div_left i hnu) ▸ blockEndRewards nu hnu hAct := by
              ext j
              rw [fin_cast_apply hdiv_r, fin_cast_apply (Nat.mul_div_left i hnu)]
              dsimp only [blockEndRewards]
              exact congrArg Prod.snd (hpref_R ⟨j.val * nu + (nu - 1), by
                have h1 : (j.val + 1) * nu ≤ i * nu :=
                  Nat.mul_le_mul_right nu (Nat.succ_le_of_lt j.isLt)
                have h2 : j.val * nu + (nu - 1) < (j.val + 1) * nu := by
                  rw [Nat.add_mul, one_mul]; omega
                exact lt_of_lt_of_le h2 h1⟩).1
            have hvirt_r :
                blockCleanHistory alg u i (hdiv_r ▸ blockEndRewards nu hnu hR) = hCln := by
              rw [hrew_r, hvirt]
            have hlrn0 := blockUpdate_learner_eq_of_div alg nu hnu code aDefault
              hdiv_r u hR hvirt_r
            rw [hdec] at hlrn0
            have hlrn : P.learner (i * nu + r) u hR = Sum.inl (code.enc a ⟨r, hr⟩) := by
              dsimp only [P] at hlrn0 ⊢
              rw [hlrn0]
              simp only [hmod_r, Sum.elim_inl]
            have htr_succ0 : actuationTrace P u ω ((i * nu + r) + 1) =
                some (Fin.snoc hR (code.enc a ⟨r, hr⟩,
                  (ω (i * nu + r)).2 (P.agent (i * nu + r)
                    (Fin.snoc yR ((ω (i * nu + r)).1 (code.enc a ⟨r, hr⟩))))),
                  Fin.snoc yR ((ω (i * nu + r)).1 (code.enc a ⟨r, hr⟩))) := by
              rw [actuationTrace_succ, htr_R]
              dsimp only
              rw [hlrn]
            have htr_succ := actuationTrace_cast P u ω (Nat.add_assoc (i * nu) r 1) htr_succ0
            refine ⟨_, _, htr_succ, ?_, ?_⟩
            · intro j
              have hlt : j.val < i * nu + r := by omega
              rw [fin_cast_apply (Nat.add_assoc (i * nu) r 1),
                fin_cast_apply (Nat.add_assoc (i * nu) r 1)]
              exact ⟨by simp [Fin.snoc, hlt, (hpref_R j).1],
                by simp [Fin.snoc, hlt, (hpref_R j).2]⟩
            · intro s
              by_cases hs : s.val < r
              · rw [fin_cast_apply (Nat.add_assoc (i * nu) r 1)]
                have hlt_s : i * nu + s.val < i * nu + r := by omega
                simp [Fin.snoc, hlt_s, hy_R ⟨s.val, hs⟩]
              · have hseq : s = ⟨r, Nat.lt_succ_self r⟩ := by ext; simp; omega
                subst hseq
                rw [fin_cast_apply (Nat.add_assoc (i * nu) r 1)]
                simp [Fin.snoc]
        obtain ⟨hEnd, yEnd, htr_end, hpref_end, hy_end⟩ := hstep nu (le_refl nu)
        have hmul_eq : i * nu + nu = (i + 1) * nu := by rw [Nat.add_mul, one_mul]
        have htr_end' := actuationTrace_cast P u ω hmul_eq htr_end
        refine ⟨_, _, htr_end', ?_⟩
        funext j
        have hrew_cast : (fun k : Fin i ↦
            ((Nat.mul_div_left (i + 1) hnu) ▸ blockEndRewards nu hnu (hmul_eq ▸ hEnd)) k.castSucc) =
            (Nat.mul_div_left i hnu) ▸ blockEndRewards nu hnu hAct := by
          ext k
          rw [fin_cast_apply (Nat.mul_div_left (i + 1) hnu),
            fin_cast_apply (Nat.mul_div_left i hnu)]
          dsimp only [blockEndRewards]
          rw [fin_cast_apply hmul_eq]
          have hk_lt : k.val * nu + (nu - 1) < i * nu := by
            have h1 : (k.val + 1) * nu ≤ i * nu :=
              Nat.mul_le_mul_right nu (Nat.succ_le_of_lt k.isLt)
            have h2 : k.val * nu + (nu - 1) < (k.val + 1) * nu := by
              rw [Nat.add_mul, one_mul]; omega
            exact lt_of_lt_of_le h2 h1
          exact congrArg Prod.snd (hpref_end ⟨k.val * nu + (nu - 1), hk_lt⟩).1
        by_cases hj : j.val < i
        · have hj_eq : j = (⟨j.val, hj⟩ : Fin i).castSucc := by ext; rfl
          rw [hj_eq]
          simp only [blockCleanHistory, hrew_cast, hvirt, Fin.snoc_castSucc]
        · have hjeq : j = Fin.last i := by ext; simp; omega
          rw [hjeq]
          simp only [blockCleanHistory, hrew_cast, hvirt, hdec, Sum.elim_inl, id_eq, Fin.snoc_last]
          refine Prod.ext rfl ?_
          rw [fin_cast_apply (Nat.mul_div_left (i + 1) hnu)]
          dsimp only [blockEndRewards]
          rw [fin_cast_apply hmul_eq]
          have heq_t : i * nu + (nu - 1) + 1 = i * nu + nu := by omega
          have htr_last_step := actuationTrace_cast P u ω heq_t.symm htr_end
          obtain ⟨hL, yL, htr_L, hpref_L, hy_L⟩ := hstep (nu - 1) (Nat.sub_le nu 1)
          have hdiv_L : (i * nu + (nu - 1)) / nu = i := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnu,
              Nat.div_eq_of_lt (by omega : nu - 1 < nu), Nat.zero_add]
          have hmod_L : (i * nu + (nu - 1)) % nu = nu - 1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : nu - 1 < nu)]
          have hrew_L : hdiv_L ▸ blockEndRewards nu hnu hL =
              (Nat.mul_div_left i hnu) ▸ blockEndRewards nu hnu hAct := by
            ext k
            rw [fin_cast_apply hdiv_L, fin_cast_apply (Nat.mul_div_left i hnu)]
            dsimp only [blockEndRewards]
            have hk_lt : k.val * nu + (nu - 1) < i * nu := by
              have h1 : (k.val + 1) * nu ≤ i * nu :=
                Nat.mul_le_mul_right nu (Nat.succ_le_of_lt k.isLt)
              have h2 : k.val * nu + (nu - 1) < (k.val + 1) * nu := by
                rw [Nat.add_mul, one_mul]; omega
              exact lt_of_lt_of_le h2 h1
            exact congrArg Prod.snd (hpref_L ⟨k.val * nu + (nu - 1), hk_lt⟩).1
          have hvirt_L : blockCleanHistory alg u i (hdiv_L ▸ blockEndRewards nu hnu hL) = hCln := by
            rw [hrew_L, hvirt]
          have hlrn_L0 := blockUpdate_learner_eq_of_div alg nu hnu code aDefault
            hdiv_L u hL hvirt_L
          rw [hdec] at hlrn_L0
          have hlrn_L : P.learner (i * nu + (nu - 1)) u hL =
              Sum.inl (code.enc a ⟨nu - 1, by omega⟩) := by
            dsimp only [P] at hlrn_L0 ⊢
            rw [hlrn_L0]
            simp only [hmod_L, Sum.elim_inl]
          rw [actuationTrace_succ, htr_L] at htr_last_step
          dsimp only at htr_last_step
          rw [hlrn_L] at htr_last_step
          have hcomp_snoc := Option.some.inj htr_last_step
          let idxL : Fin (i * nu + (nu - 1) + 1) := ⟨i * nu + (nu - 1), Nat.lt_succ_self _⟩
          have hfst_eq := (congrFun (congrArg Prod.fst hcomp_snoc) idxL).symm
          dsimp only at hfst_eq
          rw [fin_cast_apply heq_t.symm] at hfst_eq
          simp only [idxL] at hfst_eq
          simp only [Fin.val_last]
          rw [hfst_eq]
          have hagent_eq : P.agent (i * nu + (nu - 1))
              (Fin.snoc yL ((ω (i * nu + (nu - 1))).1 (code.enc a ⟨nu - 1, by omega⟩))) = a := by
            dsimp only [P, blockUpdateProtocol]
            have hmod_zero : (i * nu + (nu - 1) + 1) % nu = 0 := by
              have : i * nu + (nu - 1) + 1 = (i + 1) * nu := by rw [Nat.add_mul, one_mul]; omega
              rw [this, Nat.mul_mod_left]
            rw [dite_eq_left hmod_zero]
            refine hcode a _ fun s ↦ ?_
            by_cases hs : s.val < nu - 1
            · have hlt_s : i * nu + s.val < i * nu + (nu - 1) := by omega
              have hfin_eq : (⟨((i * nu + (nu - 1)) / nu) * nu + s.val,
                  (by rw [hdiv_L]; omega)⟩ : Fin (i * nu + (nu - 1) + 1)) =
                  ⟨i * nu + s.val, by omega⟩ := by
                ext; simp [hdiv_L]
              rw [hfin_eq]
              simp only [Fin.snoc, hlt_s, ↓reduceDIte, Fin.castLT, hy_L ⟨s.val, hs⟩]
              exact hω (i * nu + s.val) (code.enc a s)
            · have hseq : s = ⟨nu - 1, by omega⟩ := by ext; simp; omega
              rw [hseq]
              have hfin_eq : (⟨((i * nu + (nu - 1)) / nu) * nu + (nu - 1),
                  (by rw [hdiv_L]; omega)⟩ : Fin (i * nu + (nu - 1) + 1)) =
                  Fin.last (i * nu + (nu - 1)) := by
                ext; simp [hdiv_L]
              rw [hfin_eq, Fin.snoc_last]
              exact hω (i * nu + (nu - 1)) (code.enc a ⟨nu - 1, by omega⟩)
          rw [hagent_eq]
          simp [Fin.snoc, blockCleanOmega]

/-- Pathwise coupling of stopping time and output estimate under `InOutputSupportOmega W ω`
for Scheme 1 (`\label{lem:update-wrapper-modelS}`, Appendix A):
`τ(P, u, ω) = n_u · τ_clean(alg, u, ω_cln)` and `estimate(P, u, ω) = estimate(alg, u, ω_cln)`. -/
theorem blockUpdateProtocol_stopTime_and_estimate {K : ℕ} {U : Type*}
    (W : DiscreteChannel (Fin K) (Fin K)) (alg : CleanBAIAlgorithm K U) (nu : ℕ) (hnu : 0 < nu)
    (code : BlockCode (Fin K) (Fin K) nu (Fin K)) (hcode : IsZeroErrorCode W code)
    (aDefault : Fin K) (u : U) {ω : ActuationOmega K} (hω : InOutputSupportOmega W ω) :
    actuationStopTime (blockUpdateProtocol alg nu hnu code aDefault) u ω =
        (nu : ℕ∞) * cleanStopTime alg u (blockCleanOmega nu ω) ∧
      actuationEstimate (blockUpdateProtocol alg nu hnu code aDefault) u ω =
        cleanEstimate alg u (blockCleanOmega nu ω) := by
  let P := blockUpdateProtocol alg nu hnu code aDefault
  let ωCln := blockCleanOmega nu ω
  have hiff : ∀ (i : ℕ) (aHat : Fin K),
      (cleanStoppedAt alg u ωCln i ∧ cleanEstimate alg u ωCln = some aHat) ↔
      (actuationStoppedAt P u ω (i * nu) ∧ actuationEstimate P u ω = some aHat) := by
    intro i aHat
    have hinv := blockUpdate_trace_invariant W alg nu hnu code hcode aDefault u hω i
    constructor
    · rintro ⟨⟨hCln, htr_cln, aHat', hdec⟩, hest⟩
      have ha_eq : aHat' = aHat := by
        have h1 := cleanEstimate_eq_of_stoppedAt alg u ωCln htr_cln hdec
        rw [hest] at h1
        exact (Option.some.inj h1).symm
      subst ha_eq
      rw [htr_cln] at hinv
      obtain ⟨hAct, yAct, htr_act, hvirt⟩ := hinv
      have hlrn0 := blockUpdate_learner_eq_of_div alg nu hnu code aDefault
        (Nat.mul_div_left i hnu) u hAct hvirt
      rw [hdec] at hlrn0
      simp only [Sum.elim_inr] at hlrn0
      exact ⟨⟨hAct, yAct, htr_act, aHat', hlrn0⟩,
        actuationEstimate_eq_of_stoppedAt P u ω htr_act hlrn0⟩
    · rintro ⟨⟨hAct, yAct, htr_act, aHat', hlrn⟩, hest⟩
      have ha_eq : aHat' = aHat := by
        have h1 := actuationEstimate_eq_of_stoppedAt P u ω htr_act hlrn
        rw [hest] at h1
        exact (Option.some.inj h1).symm
      subst ha_eq
      cases htr_cln : cleanTrace alg u ωCln i with
      | none =>
        rw [htr_cln] at hinv
        rw [hinv] at htr_act
        cases htr_act
      | some hCln =>
        rw [htr_cln] at hinv
        obtain ⟨hAct', yAct', htr_act', hvirt⟩ := hinv
        rw [htr_act] at htr_act'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj htr_act')
        have hlrn0 := blockUpdate_learner_eq_of_div alg nu hnu code aDefault
          (Nat.mul_div_left i hnu) u hAct hvirt
        dsimp only [P] at hlrn
        rw [hlrn0] at hlrn
        cases hdec : alg.decide i u hCln with
        | inl a => rw [hdec] at hlrn; simp at hlrn
        | inr aHat'' =>
          rw [hdec] at hlrn
          simp only [Sum.elim_inr] at hlrn
          have heq_a : aHat'' = aHat' := Sum.inr.inj hlrn
          subst heq_a
          exact ⟨⟨hCln, htr_cln, aHat'', hdec⟩,
            cleanEstimate_eq_of_stoppedAt alg u ωCln htr_cln hdec⟩
  have hstop_all : ∀ t : ℕ, actuationStoppedAt P u ω t → ∃ i : ℕ, t = i * nu := by
    intro t ⟨hAct, yAct, htr_act, aHat, hlrn⟩
    refine ⟨t / nu, ?_⟩
    by_contra hne
    have hmod_pos : 0 < t % nu := by
      have hdiv := Nat.div_add_mod t nu
      rw [Nat.mul_comm] at hdiv
      omega
    let t0 := (t / nu) * nu
    have ht0_le : t0 ≤ t := Nat.div_mul_le_self t nu
    have htr_not_none : actuationTrace P u ω t0 ≠ none := by
      intro hnone
      have hnone_t := actuationTrace_none_of_le P u ω ht0_le hnone
      rw [hnone_t] at htr_act
      cases htr_act
    have hinv := blockUpdate_trace_invariant W alg nu hnu code hcode aDefault u hω (t / nu)
    cases htr_cln : cleanTrace alg u ωCln (t / nu) with
    | none =>
      rw [htr_cln] at hinv
      exact htr_not_none hinv
    | some hCln =>
      rw [htr_cln] at hinv
      obtain ⟨hAct0, yAct0, htr_act0, hvirt0⟩ := hinv
      cases hdec : alg.decide (t / nu) u hCln with
      | inl a =>
        have hrew_eq : blockEndRewards nu hnu hAct =
            (Nat.mul_div_left (t / nu) hnu) ▸ blockEndRewards nu hnu hAct0 := by
          ext j
          rw [fin_cast_apply (Nat.mul_div_left (t / nu) hnu)]
          dsimp only [blockEndRewards]
          have hj_lt : j.val * nu + (nu - 1) < (t / nu) * nu := by
            have h1 : (j.val + 1) * nu ≤ (t / nu) * nu :=
              Nat.mul_le_mul_right nu (Nat.succ_le_of_lt j.isLt)
            have h2 : j.val * nu + (nu - 1) < (j.val + 1) * nu := by
              rw [Nat.add_mul, one_mul]; omega
            exact lt_of_lt_of_le h2 h1
          have hpref : ∀ (t' : ℕ) (ht' : t0 ≤ t') (hS : Fin t' → Fin K × ℝ)
              (yS : Fin t' → Fin K),
              actuationTrace P u ω t' = some (hS, yS) →
              ∀ k : Fin t0, hS ⟨k.val, by omega⟩ = hAct0 k := by
            intro t' ht'
            induction t', ht' using Nat.le_induction with
            | base =>
              intro hS yS htr_S k
              rw [htr_act0] at htr_S
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj htr_S)
              rfl
            | succ t' ht' ihs =>
              intro hS yS htr_S k
              rw [actuationTrace_succ] at htr_S
              cases htr_prev : actuationTrace P u ω t' with
              | none => rw [htr_prev] at htr_S; cases htr_S
              | some pair =>
                rw [htr_prev] at htr_S
                dsimp only at htr_S
                cases hlrn_prev : P.learner t' u pair.1 with
                | inr _ => rw [hlrn_prev] at htr_S; cases htr_S
                | inl x =>
                  rw [hlrn_prev] at htr_S
                  have hp := Prod.mk.inj (Option.some.inj htr_S)
                  have hk_lt : k.val < t' := by omega
                  have h1 : hS ⟨k.val, by omega⟩ = pair.1 ⟨k.val, hk_lt⟩ := by
                    have h2 := congrFun hp.1 ⟨k.val, by omega⟩
                    simp only [Fin.snoc, hk_lt, ↓reduceDIte] at h2
                    exact h2.symm
                  exact h1.trans (ihs pair.1 pair.2 htr_prev k)
          have h2 := hpref t ht0_le hAct yAct htr_act ⟨j.val * nu + (nu - 1), hj_lt⟩
          exact congrArg Prod.snd h2
        have hvirt_cast :
            blockCleanHistory alg u (t / nu) (blockEndRewards nu hnu hAct) = hCln := by
          rw [hrew_eq, hvirt0]
        have hlrn_t := blockUpdate_learner_eq_of_div alg nu hnu code aDefault rfl u hAct hvirt_cast
        rw [hdec] at hlrn_t
        dsimp only [P] at hlrn
        rw [hlrn_t] at hlrn
        simp at hlrn
      | inr aHat' =>
        have hlrn0 := blockUpdate_learner_eq_of_div alg nu hnu code aDefault
          (Nat.mul_div_left (t / nu) hnu) u hAct0 hvirt0
        rw [hdec] at hlrn0
        have hnone1 : actuationTrace P u ω (t0 + 1) = none := by
          rw [actuationTrace_succ, htr_act0]
          dsimp only
          exact hlrn0 ▸ rfl
        have hle1 : t0 + 1 ≤ t := by
          have hdiv := Nat.div_add_mod t nu
          rw [Nat.mul_comm] at hdiv
          omega
        have hnone_t := actuationTrace_none_of_le P u ω hle1 hnone1
        rw [hnone_t] at htr_act
        cases htr_act
  constructor
  · by_cases hex : ∃ i : ℕ, cleanStoppedAt alg u ωCln i
    · obtain ⟨i, hi⟩ := hex
      have hst_cln : cleanStopTime alg u ωCln = i := cleanStopTime_eq_of_stoppedAt alg u ωCln hi
      obtain ⟨hCln, htr_cln, aHat, hdec⟩ := hi
      have hest_cln := cleanEstimate_eq_of_stoppedAt alg u ωCln htr_cln hdec
      obtain ⟨hst_act, _⟩ := (hiff i aHat).mp ⟨⟨hCln, htr_cln, aHat, hdec⟩, hest_cln⟩
      rw [actuationStopTime_eq_of_stoppedAt P u ω hst_act, hst_cln, Nat.cast_mul, mul_comm]
    · have hst_cln : cleanStopTime alg u ωCln = ⊤ := by
        rw [cleanStopTime_def]
        refine eq_top_iff.mpr (le_iInf₂ fun i hi ↦ False.elim (hex ⟨i, hi⟩))
      have hst_act : actuationStopTime P u ω = ⊤ := by
        rw [actuationStopTime_def]
        refine eq_top_iff.mpr (le_iInf₂ fun t ht ↦ ?_)
        obtain ⟨i, rfl⟩ := hstop_all t ht
        obtain ⟨hAct, yAct, htr_act, aHat, hlrn⟩ := ht
        have hest_act := actuationEstimate_eq_of_stoppedAt P u ω htr_act hlrn
        obtain ⟨hst_i, _⟩ := (hiff i aHat).mpr ⟨⟨hAct, yAct, htr_act, aHat, hlrn⟩, hest_act⟩
        exact False.elim (hex ⟨i, hst_i⟩)
      rw [hst_act, hst_cln]
      simp [ENat.mul_top (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnu))]
  · by_cases hex : ∃ i : ℕ, cleanStoppedAt alg u ωCln i
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hCln, htr_cln, aHat, hdec⟩ := hi
      have hest_cln := cleanEstimate_eq_of_stoppedAt alg u ωCln htr_cln hdec
      obtain ⟨_, hest_act⟩ := (hiff i aHat).mp ⟨⟨hCln, htr_cln, aHat, hdec⟩, hest_cln⟩
      rw [hest_act, hest_cln]
    · have hest_cln : cleanEstimate alg u ωCln = none := by
        classical
        rw [cleanEstimate_def, dite_eq_right hex]
      have hest_act : actuationEstimate P u ω = none := by
        classical
        rw [actuationEstimate_def]
        refine dite_eq_right ?_
        rintro ⟨t, ht⟩
        obtain ⟨i, rfl⟩ := hstop_all t ht
        obtain ⟨hAct, yAct, htr_act, aHat, hlrn⟩ := ht
        have h1 := actuationEstimate_eq_of_stoppedAt P u ω htr_act hlrn
        obtain ⟨hst_i, _⟩ := (hiff i aHat).mpr ⟨⟨hAct, yAct, htr_act, aHat, hlrn⟩, h1⟩
        exact hex ⟨i, hst_i⟩
      rw [hest_act, hest_cln]

/-- Proposition 2: `blockUpdateProtocol` is `δ`-correct over
`(W, B)` whenever `alg` is `δ`-correct on `B` and `code` is a zero-error block code. -/
theorem isDeltaCorrectActuation_blockUpdateProtocol {K : ℕ} {U : Type*} [MeasurableSpace U]
    (W : DiscreteChannel (Fin K) (Fin K)) {B : BanditInstance K} (hB : IsProbBandit B)
    (ρ : Measure U) (δ : ℝ) {alg : CleanBAIAlgorithm K U}
    (halg : IsMeasurableCleanAlg alg) (nu : ℕ) (hnu : 0 < nu)
    (code : BlockCode (Fin K) (Fin K) nu (Fin K))
    (hcode : IsZeroErrorCode W code) (aDefault : Fin K) (aStar : Fin K)
    (hcorr : IsDeltaCorrectClean B ρ δ alg aStar) :
    IsDeltaCorrectActuation W B ρ δ (blockUpdateProtocol alg nu hnu code aDefault) aStar := by
  have : ∀ a : Fin K, IsProbabilityMeasure (B.rewardMeasure a) := hB
  have : IsProbabilityMeasure (actuationMeasure W B) := isProbabilityMeasure_actuationMeasure W hB
  have : IsProbabilityMeasure (cleanMeasure B) := isProbabilityMeasure_cleanMeasure hB
  let P := blockUpdateProtocol alg nu hnu code aDefault
  have hae : ∀ᵐ p : U × ActuationOmega K ∂(ρ.prod (actuationMeasure W B)),
      InOutputSupportOmega W p.2 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_inOutputSupportOmega W hB)
  have hmeas_eq :
      (ρ.prod (actuationMeasure W B)) {p : U × ActuationOmega K |
          actuationEstimate P p.1 p.2 = some aStar} =
        (ρ.prod (cleanMeasure B)) {p : U × CleanOmega K |
          cleanEstimate alg p.1 p.2 = some aStar} := by
    have hae_iff : ∀ᵐ p : U × ActuationOmega K ∂(ρ.prod (actuationMeasure W B)),
        (p ∈ {p : U × ActuationOmega K | actuationEstimate P p.1 p.2 = some aStar}) ↔
        (p ∈ (Prod.map id (blockCleanOmega nu)) ⁻¹'
          {p : U × CleanOmega K | cleanEstimate alg p.1 p.2 = some aStar}) := by
      filter_upwards [hae] with p hp
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [(blockUpdateProtocol_stopTime_and_estimate W alg nu hnu code hcode aDefault p.1 hp).2]
      rfl
    have hmeas_bc : Measurable (blockCleanOmega (K := K) nu) :=
      Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply (i * nu + (nu - 1)))
    have hmap_prod : (ρ.prod (actuationMeasure W B)).map (Prod.map id (blockCleanOmega nu)) =
        ρ.prod (cleanMeasure B) := by
      rw [← Measure.map_prod_map _ _ measurable_id hmeas_bc, Measure.map_id,
        map_blockCleanOmega W hB nu hnu]
    have hset_meas : MeasurableSet {p : U × CleanOmega K |
        cleanEstimate alg p.1 p.2 = some aStar} :=
      measurableSet_cleanEstimate_eq_some halg aStar
    rw [measure_congr (Filter.eventuallyEqSet_iff.mpr hae_iff), ← hmap_prod,
      Measure.map_apply (measurable_id.prodMap hmeas_bc) hset_meas]
  rw [isDeltaCorrectActuation_def, hmeas_eq]
  exact hcorr

/-- Corollary 1: if `alg` stops in at most `N` clean pulls, then `blockUpdateProtocol` stops in at
most `n_u · N` physical rounds on `InOutputSupportOmega W ω`. -/
theorem blockUpdateProtocol_stopTime_le_of_le {K : ℕ} {U : Type*}
    (W : DiscreteChannel (Fin K) (Fin K)) (alg : CleanBAIAlgorithm K U) (nu : ℕ) (hnu : 0 < nu)
    (code : BlockCode (Fin K) (Fin K) nu (Fin K)) (hcode : IsZeroErrorCode W code)
    (aDefault : Fin K) (u : U) {ω : ActuationOmega K} (hω : InOutputSupportOmega W ω)
    {N : ℕ} (hN : cleanStopTime alg u (blockCleanOmega nu ω) ≤ N) :
    actuationStopTime (blockUpdateProtocol alg nu hnu code aDefault) u ω ≤ ((nu * N : ℕ) : ℕ∞) := by
  rw [(blockUpdateProtocol_stopTime_and_estimate W alg nu hnu code hcode aDefault u hω).1,
    Nat.cast_mul]
  gcongr

end Scheme1BlockUpdate

/-! ### 2. Typewriter Anchors $C_5$ and $C_6$ (Corollary 2) -/

section TypewriterAnchors

/-- Corollary 2: on the one-sided typewriter channel with
`ε ∈ (0, 1)`, both $K = 5$ and $K = 6$ satisfy $n^\star(K) = 2$ and admit a zero-error update
wrapper preserving `δ`-correctness with physical round count `τ ≤ 2 · τ_clean`. -/
theorem typewriter_five_six_update_wrapper {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    minBlocklength (cycleGraph 5) 5 = 2 ∧
    minBlocklength (cycleGraph 6) 6 = 2 ∧
    (∀ {U : Type*} [MeasurableSpace U] (B : BanditInstance 5), IsProbBandit B →
      ∀ (ρ : Measure U) [IsProbabilityMeasure ρ] (δ : ℝ) (alg : CleanBAIAlgorithm 5 U),
      IsMeasurableCleanAlg alg → ∀ (aStar : Fin 5),
      IsDeltaCorrectClean B ρ δ alg aStar →
      IsDeltaCorrectActuation (typewriterChannel 5 ε (le_of_lt hε₀) (le_of_lt hε₁)) B ρ δ
        (blockUpdateProtocol alg 2 (by omega) cycleFiveSlopeCode 0) aStar) ∧
    (∃ code6 : BlockCode (Fin 6) (Fin 6) 2 (Fin 6),
      IsZeroErrorCode (typewriterChannel 6 ε (le_of_lt hε₀) (le_of_lt hε₁)) code6 ∧
      ∀ {U : Type*} [MeasurableSpace U] (B : BanditInstance 6), IsProbBandit B →
        ∀ (ρ : Measure U) [IsProbabilityMeasure ρ] (δ : ℝ) (alg : CleanBAIAlgorithm 6 U),
        IsMeasurableCleanAlg alg → ∀ (aStar : Fin 6),
        IsDeltaCorrectClean B ρ δ alg aStar →
        IsDeltaCorrectActuation (typewriterChannel 6 ε (le_of_lt hε₀) (le_of_lt hε₁)) B ρ δ
          (blockUpdateProtocol alg 2 (by omega) code6 0) aStar) := by
  have hn5 := minBlocklength_cycleGraph_five
  have hn6 := minBlocklength_cycleGraph_six
  have hcode5 := isZeroErrorCode_cycleFiveSlopeCode hε₀ hε₁
  have hex6 : ∃ code6 : BlockCode (Fin 6) (Fin 6) 2 (Fin 6),
      IsZeroErrorCode (typewriterChannel 6 ε (le_of_lt hε₀) (le_of_lt hε₁)) code6 := by
    have h6 : Fintype.card (Fin 6) ≤
        ((confusabilityGraph
          (typewriterChannel 6 ε (le_of_lt hε₀) (le_of_lt hε₁))).strongPow 2).indepNum := by
      rw [Fintype.card_fin, confusabilityGraph_typewriterChannel 6 hε₀ hε₁]
      have hsq := indepNum_strongPow_cycleGraph_two_mul (by omega : 1 ≤ 3) (by omega : 1 ≤ 2)
      have hmul : 2 * 3 = 6 := rfl
      rw [hmul] at hsq
      omega
    exact (nonempty_zeroErrorCode_iff_le_indepNum
      (typewriterChannel 6 ε (le_of_lt hε₀) (le_of_lt hε₁)) 2).mpr h6
  obtain ⟨code6, hcode6⟩ := hex6
  refine ⟨hn5, hn6, ?_, code6, hcode6, ?_⟩
  · intro U _ B hB ρ _ δ alg halg aStar hcorr
    exact isDeltaCorrectActuation_blockUpdateProtocol _ hB ρ δ halg 2 (by omega)
      cycleFiveSlopeCode hcode5 0 aStar hcorr
  · intro U _ B hB ρ _ δ alg halg aStar hcorr
    exact isDeltaCorrectActuation_blockUpdateProtocol _ hB ρ δ halg 2 (by omega)
      code6 hcode6 0 aStar hcorr

end TypewriterAnchors

end Papers.arxiv_2604_02255
