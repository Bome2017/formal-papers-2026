module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumadhu Rubaiyat, Jorge I. Poveda,
   "Fixed-Time ISS for Interconnected Discrete-Time Systems, Part I: Extinction-Based Lyapunov
   Functions", arXiv:2610.00657, https://arxiv.org/abs/2610.00657. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00657.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Characterization of the Fixed-Time Extinction Property

This module proves Lemma 1, giving the exact equivalence
between the fixed-time extinction class $\bigcup_{M \ge 1} \mathcal{E}_{\mathrm{FxT}}^M$ and the
pair of small-argument dominance and global linear-minus-constant lower bound conditions, together
with strict contraction of the monotone envelope $h_\psi$ and core canonical families (identity,
two-power, and prescribed-envelope constructions).

## Main declarations

- `hasFxTExtinction_iff_deadZone_and_lowerBound`: Lemma 1,
  necessary and sufficient characterization of the fixed-time extinction property.
- `MemFxTExtinction.monotoneEnvelope_lt_self`: strict contraction $h_\psi(s) < s$ for $s > 0$.
- `MemFxTExtinction.exists_deadZone`, `MemFxTExtinction.exists_envelope_upperBound`: extracted
  dead-zone and global upper bound for $h_\psi$.
- `memFxTExtinction_id`: $\psi(s) = s \in \mathcal{E}_{\mathrm{FxT}}^1$.
- `hasFxTExtinction_twoPower`: $\psi(s) = a s^p + b s^q \in \mathcal{E}_{\mathrm{FxT}}^M$ for
  $a, b > 0$ and $0 < p < 1 < q$.
- `hasFxTExtinction_sub_of_envelope`: construction of $\psi(s) = s - H(s)$ with $h_\psi = H$.

## Source correspondence

Formalizes `arXiv:2610.00657` (`ACC2026.tex`):
- Section II.B, Lemma 1 and Section V.A (Proof of Lemma 1).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2610_00657

/-! ## Proof of Lemma 1: Characterization of Fixed-Time Extinction -/

/-- Sufficiency criterion for fixed-time extinction: a positive-definite function
$\psi \in \mathcal{PD}$ satisfying $\psi(s) \ge s$ on $[0, \varepsilon]$ ($\varepsilon > 0$) and
$\psi(s) \ge s - H$ on $[0, \infty)$ belongs to $\mathcal{E}_{\mathrm{FxT}}^M$ for some finite
$M \ge 1$. -/
theorem hasFxTExtinction_of_deadZone_and_lowerBound {ψ : ℝ → ℝ}
    (hψ : Dynamics.HybridInclusion.IsPosDefScalar ψ)
    (ε H : ℝ) (hε : 0 < ε)
    (hsmall : ∀ s : ℝ, 0 ≤ s → s ≤ ε → s ≤ ψ s)
    (hlarge : ∀ s : ℝ, 0 ≤ s → s - H ≤ ψ s) :
    HasFxTExtinction ψ := by
  set H' : ℝ := max H 0
  have hH'_nonneg : 0 ≤ H' := le_max_right H 0
  have hdead : ∀ s, 0 ≤ s → s ≤ ε → monotoneEnvelope ψ s = 0 := fun s hs hsε ↦ by
    refine le_antisymm ?_ (monotoneEnvelope_nonneg hψ.1 s)
    refine monotoneEnvelope_le_of_forall_le hs fun r hr ↦ ?_
    rw [posPartGap_apply]
    exact max_le (sub_nonpos.mpr (hsmall r hr.1 (hr.2.trans hsε))) le_rfl
  have hbound : ∀ s, 0 ≤ s → monotoneEnvelope ψ s ≤ H' := fun s hs ↦ by
    refine monotoneEnvelope_le_of_forall_le hs fun r hr ↦ ?_
    rw [posPartGap_apply]
    exact max_le (by linarith [hlarge r hr.1, le_max_left H 0]) hH'_nonneg
  by_cases hHε : H' ≤ ε
  · refine hasFxTExtinction_iff.mpr ⟨2, memFxTExtinction_iff.mpr ⟨by omega, hψ, fun s hs ↦ ?_⟩⟩
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact hdead _ (monotoneEnvelope_nonneg hψ.1 s) ((hbound s hs).trans hHε)
  · push Not at hHε
    have hK_ne : (Icc ε H').Nonempty := ⟨ε, le_rfl, hHε.le⟩
    have hsub : Icc ε H' ⊆ Ici (0 : ℝ) := fun s hs ↦ hε.le.trans hs.1
    have hcont : ContinuousOn (fun s ↦ s - monotoneEnvelope ψ s) (Icc ε H') :=
      continuousOn_id.sub ((monotoneEnvelope_continuousOn hψ.1).mono hsub)
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hK_ne hcont
    set δ : ℝ := s₀ - monotoneEnvelope ψ s₀
    have hs₀_pos : 0 < s₀ := hε.trans_le hs₀.1
    have hδ_pos : 0 < δ := sub_pos.mpr (monotoneEnvelope_lt_self hψ hs₀_pos)
    have hdrop : ∀ x, ε ≤ x → x ≤ H' → monotoneEnvelope ψ x ≤ x - δ := fun x hx1 hx2 ↦ by
      have hle : δ ≤ x - monotoneEnvelope ψ x := hmin ⟨hx1, hx2⟩
      linarith
    obtain ⟨L, hL⟩ := exists_nat_gt ((H' - ε) / δ)
    have hL_mul : H' - ε < (L : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hL
    have hstep : ∀ (k : ℕ) (v : ℝ), 0 ≤ v → v ≤ H' →
        (monotoneEnvelope ψ)^[k] v ≤ ε ∨ (monotoneEnvelope ψ)^[k] v ≤ v - (k : ℝ) * δ := by
      intro k
      induction k with
      | zero =>
        intro v _ _
        right; simp
      | succ k ih =>
        intro v hv0 hvH
        have hkv_nonneg : 0 ≤ (monotoneEnvelope ψ)^[k] v :=
          iterate_monotoneEnvelope_nonneg hψ.1 k hv0
        have hkv_le_H' : (monotoneEnvelope ψ)^[k] v ≤ H' := by
          cases k with
          | zero => simpa using hvH
          | succ m =>
            rw [Function.iterate_succ_apply']
            exact hbound _ (iterate_monotoneEnvelope_nonneg hψ.1 m hv0)
        rcases ih v hv0 hvH with hle_ε | hdrop_k
        · left
          rw [Function.iterate_succ_apply']
          rw [hdead _ hkv_nonneg hle_ε]
          exact hε.le
        · by_cases hkv_ε : (monotoneEnvelope ψ)^[k] v ≤ ε
          · left
            rw [Function.iterate_succ_apply', hdead _ hkv_nonneg hkv_ε]
            exact hε.le
          · push Not at hkv_ε
            right
            rw [Function.iterate_succ_apply']
            have hd := hdrop ((monotoneEnvelope ψ)^[k] v) hkv_ε.le hkv_le_H'
            push_cast
            linarith
    refine hasFxTExtinction_iff.mpr ⟨L + 2, memFxTExtinction_iff.mpr ⟨by omega, hψ, fun s hs ↦ ?_⟩⟩
    have h1_nonneg : 0 ≤ monotoneEnvelope ψ s := monotoneEnvelope_nonneg hψ.1 s
    have h1_le : monotoneEnvelope ψ s ≤ H' := hbound s hs
    have hL_le : (monotoneEnvelope ψ)^[L] (monotoneEnvelope ψ s) ≤ ε := by
      rcases hstep L (monotoneEnvelope ψ s) h1_nonneg h1_le with h | h
      · exact h
      · linarith
    have hL1_eq : (monotoneEnvelope ψ)^[L + 2] s =
        monotoneEnvelope ψ ((monotoneEnvelope ψ)^[L] (monotoneEnvelope ψ s)) := by
      rw [show L + 2 = (L + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply]
    rw [hL1_eq]
    exact hdead _ (iterate_monotoneEnvelope_nonneg hψ.1 L h1_nonneg) hL_le

private lemma iterate_pos_of_forall_pos {f : ℝ → ℝ} (hf : ∀ s, 0 < s → 0 < f s) :
    ∀ (k : ℕ) (s : ℝ), 0 < s → 0 < f^[k] s := by
  intro k
  induction k with
  | zero => intro s hs; simpa using hs
  | succ k ih =>
    intro s hs
    rw [Function.iterate_succ_apply']
    exact hf _ (ih s hs)

private lemma surj_Ici_of_unbounded {f : ℝ → ℝ} (hcont : ContinuousOn f (Ici 0))
    (h0 : f 0 = 0) (hunbdd : ∀ M : ℝ, ∃ s, 0 ≤ s ∧ M < f s) :
    ∀ y : ℝ, 0 ≤ y → ∃ s : ℝ, 0 ≤ s ∧ f s = y := by
  intro y hy
  obtain ⟨b, hb0, hby⟩ := hunbdd y
  have hy_mem : y ∈ Icc (f 0) (f b) := ⟨by rwa [h0], hby.le⟩
  obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc hb0 (hcont.mono Icc_subset_Ici_self) hy_mem
  exact ⟨s, hs.1, hseq⟩

/-- Dead-zone necessity for fixed-time extinction: if $\psi \in \mathcal{E}_{\mathrm{FxT}}^M$ for
some $M \ge 1$, then there exists $\varepsilon > 0$ such that $h_\psi(s) = 0$ (and $\psi(s) \ge s$)
for all $s \in [0, \varepsilon]$. -/
theorem MemFxTExtinction.exists_deadZone {M : ℕ} {ψ : ℝ → ℝ} (hψ : MemFxTExtinction M ψ) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ s : ℝ, 0 ≤ s → s ≤ ε → monotoneEnvelope ψ s = 0) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ ε → s ≤ ψ s) := by
  obtain ⟨_, hpd, hext⟩ := memFxTExtinction_iff.mp hψ
  have hex : ∃ ε : ℝ, 0 < ε ∧ monotoneEnvelope ψ ε = 0 := by
    by_contra hno
    push Not at hno
    have hpos : ∀ s : ℝ, 0 < s → 0 < monotoneEnvelope ψ s := fun s hs ↦
      lt_of_le_of_ne (monotoneEnvelope_nonneg hpd.1 s) (Ne.symm (hno s hs))
    have hMpos : 0 < (monotoneEnvelope ψ)^[M] 1 :=
      iterate_pos_of_forall_pos hpos M 1 zero_lt_one
    linarith [hext 1 zero_le_one]
  obtain ⟨ε, hε_pos, hε_zero⟩ := hex
  have hzero_on : ∀ s : ℝ, 0 ≤ s → s ≤ ε → monotoneEnvelope ψ s = 0 := fun s hs hsε ↦
    le_antisymm
      (hε_zero ▸ monotoneEnvelope_monotoneOn hpd.1 hs hε_pos.le hsε)
      (monotoneEnvelope_nonneg hpd.1 s)
  refine ⟨ε, hε_pos, hzero_on, fun s hs hsε ↦ ?_⟩
  have hgap : posPartGap ψ s ≤ 0 :=
    (posPartGap_le_monotoneEnvelope hpd.1 hs le_rfl).trans (hzero_on s hs hsε).le
  rw [posPartGap_apply] at hgap
  linarith [le_max_left (s - ψ s) 0]

/-- Global boundedness necessity for fixed-time extinction: if
$\psi \in \mathcal{E}_{\mathrm{FxT}}^M$ for some $M \ge 1$, then the monotone envelope $h_\psi$ is
globally bounded on $[0, \infty)$ by some $H > 0$, and consequently $\psi(s) \ge s - H$ for all
$s \ge 0$. -/
theorem MemFxTExtinction.exists_envelope_upperBound {M : ℕ} {ψ : ℝ → ℝ}
    (hψ : MemFxTExtinction M ψ) :
    ∃ H : ℝ, 0 < H ∧ (∀ s : ℝ, 0 ≤ s → monotoneEnvelope ψ s ≤ H) ∧
      (∀ s : ℝ, 0 ≤ s → s - H ≤ ψ s) := by
  obtain ⟨_, hpd, hext⟩ := memFxTExtinction_iff.mp hψ
  have hbdd : ∃ B : ℝ, ∀ s : ℝ, 0 ≤ s → monotoneEnvelope ψ s ≤ B := by
    by_contra hunbdd
    push Not at hunbdd
    have hsurj : ∀ y : ℝ, 0 ≤ y → ∃ s : ℝ, 0 ≤ s ∧ monotoneEnvelope ψ s = y :=
      surj_Ici_of_unbounded (monotoneEnvelope_continuousOn hpd.1)
        (monotoneEnvelope_zero hpd.2.1) hunbdd
    have hiter_surj : ∀ (k : ℕ) (y : ℝ), 0 ≤ y →
        ∃ s : ℝ, 0 ≤ s ∧ (monotoneEnvelope ψ)^[k] s = y := by
      intro k
      induction k with
      | zero => intro y hy; exact ⟨y, hy, rfl⟩
      | succ k ih =>
        intro y hy
        obtain ⟨u, hu0, hueq⟩ := hsurj y hy
        obtain ⟨s, hs0, hseq⟩ := ih u hu0
        exact ⟨s, hs0, by rw [Function.iterate_succ_apply', hseq, hueq]⟩
    obtain ⟨s, hs0, hseq⟩ := hiter_surj M 1 zero_le_one
    linarith [hext s hs0]
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1),
    fun s hs ↦ (hB s hs).trans (le_max_left B 1), fun s hs ↦ ?_⟩
  have hgap : posPartGap ψ s ≤ max B 1 :=
    (posPartGap_le_monotoneEnvelope hpd.1 hs le_rfl).trans
      ((hB s hs).trans (le_max_left B 1))
  rw [posPartGap_apply] at hgap
  linarith [le_max_left (s - ψ s) 0]

/-- Strict contraction of the monotone envelope: for any $\psi \in \mathcal{E}_{\mathrm{FxT}}^M$,
its monotone envelope satisfies $h_\psi(s) < s$ for every $s > 0$. -/
theorem MemFxTExtinction.monotoneEnvelope_lt_self {M : ℕ} {ψ : ℝ → ℝ}
    (hψ : MemFxTExtinction M ψ) {s : ℝ} (hs : 0 < s) :
    monotoneEnvelope ψ s < s :=
  Papers.arxiv_2610_00657.monotoneEnvelope_lt_self (memFxTExtinction_iff.mp hψ).2.1 hs

/-- Equivalent characterization of the fixed-time extinction property: a positive-definite
function $\psi \in \mathcal{PD}$ satisfies $\exists M \ge 1, \psi \in \mathcal{E}_{\mathrm{FxT}}^M$
if and only if there exist $\varepsilon > 0$ and $H \in \mathbb{R}$ such that
(a) $\psi(s) \ge s$ for all $0 \le s \le \varepsilon$, and
(b) $\psi(s) \ge s - H$ for all $s \ge 0$. -/
theorem hasFxTExtinction_iff_deadZone_and_lowerBound {ψ : ℝ → ℝ}
    (hψ : Dynamics.HybridInclusion.IsPosDefScalar ψ) :
    HasFxTExtinction ψ ↔
      ∃ ε : ℝ, ∃ H : ℝ, 0 < ε ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ ε → s ≤ ψ s) ∧
        (∀ s : ℝ, 0 ≤ s → s - H ≤ ψ s) := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := hasFxTExtinction_iff.mp h
    obtain ⟨ε, hε, _, hsmall⟩ := hM.exists_deadZone
    obtain ⟨H, _, _, hlarge⟩ := hM.exists_envelope_upperBound
    exact ⟨ε, H, hε, hsmall, hlarge⟩
  · rintro ⟨ε, H, hε, hsmall, hlarge⟩
    exact hasFxTExtinction_of_deadZone_and_lowerBound hψ ε H hε hsmall hlarge

/-! ## Canonical Extinction Families -/

/-- The identity function $\psi(s) = s$ belongs to $\mathcal{E}_{\mathrm{FxT}}^1$. -/
theorem memFxTExtinction_id : MemFxTExtinction 1 (fun s : ℝ ↦ s) := by
  refine memFxTExtinction_iff.mpr ⟨le_rfl, ⟨continuousOn_id, rfl, fun _ hr ↦ hr⟩, fun s hs ↦ ?_⟩
  rw [Function.iterate_one]
  refine le_antisymm ?_ (monotoneEnvelope_nonneg continuousOn_id s)
  refine monotoneEnvelope_le_of_forall_le hs fun r _ ↦ ?_
  simp [posPartGap_apply]

/-- Two-power dissipation function $\psi(s) = a s^p + b s^q$ ($a, b > 0$, $0 < p < 1 < q$)
has the fixed-time extinction property. -/
theorem hasFxTExtinction_twoPower {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q) :
    HasFxTExtinction (fun s : ℝ ↦ a * s ^ p + b * s ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hcont : ContinuousOn (fun s : ℝ ↦ a * s ^ p + b * s ^ q) (Ici 0) :=
    (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn).add
      (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hq0.le).continuousOn)
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar (fun s : ℝ ↦ a * s ^ p + b * s ^ q) := by
    refine ⟨hcont, ?_, fun s hs ↦ ?_⟩
    · simp [Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
    · positivity
  let ε : ℝ := a ^ (1 / (1 - p))
  have hε : 0 < ε := Real.rpow_pos_of_pos ha _
  let H : ℝ := b ^ (-(1 / (q - 1)))
  have hH : 0 < H := Real.rpow_pos_of_pos hb _
  refine hasFxTExtinction_of_deadZone_and_lowerBound hpd ε H hε (fun s hs hsε ↦ ?_) (fun s hs ↦ ?_)
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp [Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
    · have h1p : 0 < 1 - p := sub_pos.mpr hp1
      have hpow : s ^ (1 - p) ≤ a := by
        calc s ^ (1 - p) ≤ ε ^ (1 - p) :=
              Real.rpow_le_rpow hs hsε h1p.le
          _ = a := by
              dsimp [ε]
              rw [← Real.rpow_mul ha.le, one_div_mul_cancel h1p.ne', Real.rpow_one]
      have hsp : s ≤ a * s ^ p := by
        calc s = s ^ (1 - p) * s ^ p := by
              rw [← Real.rpow_add hs_pos, sub_add_cancel, Real.rpow_one]
          _ ≤ a * s ^ p := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hs p)
      have hbq : 0 ≤ b * s ^ q := mul_nonneg hb.le (Real.rpow_nonneg hs q)
      linarith
  · by_cases hsH : s ≤ H
    · have hnonneg : 0 ≤ a * s ^ p + b * s ^ q := by
        have h1 : 0 ≤ a * s ^ p := mul_nonneg ha.le (Real.rpow_nonneg hs p)
        have h2 : 0 ≤ b * s ^ q := mul_nonneg hb.le (Real.rpow_nonneg hs q)
        linarith
      linarith
    · push Not at hsH
      have hs_pos : 0 < s := hH.trans hsH
      have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
      have hpow : b⁻¹ ≤ s ^ (q - 1) := by
        calc b⁻¹ = b ^ (-1 : ℝ) := (Real.rpow_neg_one b).symm
          _ = H ^ (q - 1) := by
              dsimp [H]
              rw [← Real.rpow_mul hb.le, neg_mul, one_div_mul_cancel hq1_pos.ne']
          _ ≤ s ^ (q - 1) := Real.rpow_le_rpow hH.le hsH.le hq1_pos.le
      have hsq : s ≤ b * s ^ q := by
        have hmul : 1 ≤ b * s ^ (q - 1) := by
          have := mul_le_mul_of_nonneg_left hpow hb.le
          rwa [mul_inv_cancel₀ hb.ne'] at this
        calc s = 1 * s := (one_mul s).symm
          _ ≤ (b * s ^ (q - 1)) * s := mul_le_mul_of_nonneg_right hmul hs
          _ = b * (s ^ (q - 1) * s ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = b * s ^ q := by rw [← Real.rpow_add hs_pos, sub_add_cancel]
      have hap : 0 ≤ a * s ^ p := mul_nonneg ha.le (Real.rpow_nonneg hs p)
      linarith

/-- Given a continuous, nonnegative, nondecreasing, globally bounded map $H$ on $[0, \infty)$
that vanishes on a neighborhood $[0, \varepsilon]$ of $0$ and satisfies $H(s) < s$ for all $s > 0$,
the dissipation function $\psi(s) = s - H(s)$ belongs to $\mathcal{PD}$, has monotone envelope
$h_\psi(s) = H(s)$ on $[0, \infty)$, and satisfies the fixed-time extinction property. -/
theorem hasFxTExtinction_sub_of_envelope {H : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Ici 0))
    (hH_nonneg : ∀ s, 0 ≤ s → 0 ≤ H s)
    (hH_mono : MonotoneOn H (Ici 0))
    (hH_lt : ∀ s, 0 < s → H s < s)
    {ε B : ℝ} (hε : 0 < ε) (hH_dead : ∀ s, 0 ≤ s → s ≤ ε → H s = 0)
    (hH_bdd : ∀ s, 0 ≤ s → H s ≤ B) :
    Dynamics.HybridInclusion.IsPosDefScalar (fun s ↦ s - H s) ∧
      (∀ s, 0 ≤ s → monotoneEnvelope (fun r ↦ r - H r) s = H s) ∧
      HasFxTExtinction (fun s ↦ s - H s) := by
  have hH0 : H 0 = 0 := hH_dead 0 le_rfl hε.le
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar (fun s ↦ s - H s) :=
    ⟨continuousOn_id.sub hH_cont, by simp [hH0], fun s hs ↦ sub_pos.mpr (hH_lt s hs)⟩
  have hgap : ∀ r, 0 ≤ r → posPartGap (fun t ↦ t - H t) r = H r := fun r hr ↦ by
    rw [posPartGap_apply, sub_sub_cancel, max_eq_left (hH_nonneg r hr)]
  have hgap_mono : MonotoneOn (posPartGap (fun t ↦ t - H t)) (Ici 0) := fun a ha b hb hab ↦ by
    rw [hgap a ha, hgap b hb]
    exact hH_mono ha hb hab
  have henv : ∀ s, 0 ≤ s → monotoneEnvelope (fun r ↦ r - H r) s = H s := fun s hs ↦ by
    rw [monotoneEnvelope_eq_posPartGap_of_monotoneOn hgap_mono hs, hgap s hs]
  have hext : HasFxTExtinction (fun s ↦ s - H s) :=
    hasFxTExtinction_of_deadZone_and_lowerBound hpd ε B hε
      (fun s hs hsε ↦ by rw [hH_dead s hs hsε, sub_zero])
      (fun s hs ↦ by linarith [hH_bdd s hs])
  exact ⟨hpd, henv, hext⟩

end Papers.arxiv_2610_00657
