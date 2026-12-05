module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Masters, "Computations of
   $\tilde{A}_2$ Bruhat intervals via shadows", arXiv:2607.21054,
   https://arxiv.org/abs/2607.21054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21054.Algorithm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tunnels, Alcove Types, Channels, and Left-Multiplication Symmetry on `Ã₂`

Formalizes the geometric structure lemmas for `Ã₂` under standard Lean axioms:

- Tunnel non-preservation under `sᵢ sⱼ sᵢ` (`Shadows.tex:392`, Lemma `tunnels1`).
- Alcove orientations (`IsDownwardsFacing` / `IsUpwardsFacing`) and the 6-state alcove-type
  classification `HasAlcoveType` in terms of `m + 2n (mod 6)` (`Shadows.tex:1105-1159`, Lemma
  `type`).
- Channels `gammaChannel`, the channel subgroup `channelSubgroup`, boundary panel consistency
  (`Shadows.tex:1192`, Lemma `boundary`), unique tunnel-channel intersection (`Shadows.tex:1199`,
  Proposition `once`), and exact coordinate equations for `(α + β)`-, `β`-, and `α`-channels
  (`Shadows.tex:1215-1315`).
- Left-multiplication symmetry by `s₀` on shadows of alcoves in `regionS0` (`Shadows.tex:1332`,
  Lemma `symmetry`).

## Source correspondence

- `Shadows.tex` (`arXiv:2607.21054`): Lemma `tunnels1` (`392`),
  Section 5.2 Lemma `type` (`1105-1159`), Section 5.3 (`1182-1347`).

## Formalization Notes

None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2607_21054

/-! ### Common private helpers -/

private theorem zmod3_cases_geom (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem rootAlpha_coords :
    rootAlpha.1.ofLp 0 = 1 ∧ rootAlpha.1.ofLp 1 = -1 ∧ rootAlpha.1.ofLp 2 = 0 := by
  have h : affineRefl rootAlpha 1 0 = rootAlpha := by
    rw [affineRefl_apply, coroot_rootAlpha, inner_zero_left]
    simp
  have hc := affineRefl_rootAlpha_coord 1 0
  rw [h] at hc
  simp only [ZeroMemClass.coe_zero, PiLp.zero_apply, Int.cast_one, zero_add, zero_sub] at hc
  exact hc

private theorem rootBeta_coords :
    rootBeta.1.ofLp 0 = 0 ∧ rootBeta.1.ofLp 1 = 1 ∧ rootBeta.1.ofLp 2 = -1 := by
  have h : affineRefl rootBeta 1 0 = rootBeta := by
    rw [affineRefl_apply, coroot_rootBeta, inner_zero_left]
    simp
  have hc := affineRefl_rootBeta_coord 1 0
  rw [h] at hc
  simp only [ZeroMemClass.coe_zero, PiLp.zero_apply, Int.cast_one, zero_add, zero_sub] at hc
  exact hc

private theorem rootAlphaBeta_coords :
    rootAlphaBeta.1.ofLp 0 = 1 ∧ rootAlphaBeta.1.ofLp 1 = 0 ∧ rootAlphaBeta.1.ofLp 2 = -1 := by
  have h : affineRefl rootAlphaBeta 1 0 = rootAlphaBeta := by
    rw [affineRefl_apply, coroot_rootAlphaBeta, inner_zero_left]
    simp
  have hc := affineRefl_rootAlphaBeta_coord 1 0
  rw [h] at hc
  simp only [ZeroMemClass.coe_zero, PiLp.zero_apply, Int.cast_one, zero_add, zero_sub] at hc
  exact hc

private theorem rootSystemPhi_cases {γ : E} (hγ : γ ∈ rootSystemPhi) :
    γ = rootAlpha ∨ γ = -rootAlpha ∨ γ = rootBeta ∨ γ = -rootBeta ∨
      γ = rootAlphaBeta ∨ γ = -rootAlphaBeta :=
  mem_rootSystemPhi_iff.mp hγ

private theorem gammaTunnel_neg (γ : E) (t : ℤ) :
    gammaTunnel (-γ) t = gammaTunnel γ (-t - 1) := by
  ext w
  simp only [mem_gammaTunnel_iff, inner_neg_right, Int.cast_neg, Int.cast_sub, Int.cast_one]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private theorem sameTunnel_neg (γ : E) (u v : W) :
    sameTunnel (-γ) u v ↔ sameTunnel γ u v := by
  rw [sameTunnel_def, sameTunnel_def]
  constructor
  · rintro ⟨t, hu, hv⟩
    exact ⟨-t - 1, by rwa [← gammaTunnel_neg], by rwa [← gammaTunnel_neg]⟩
  · rintro ⟨t, hu, hv⟩
    refine ⟨-t - 1, ?_, ?_⟩ <;>
      rwa [gammaTunnel_neg, show -(-t - 1) - 1 = t by ring]

private def deltaStep (j : ZMod 6) (k : ZMod 3) : ℤ × ℤ :=
  if j = 0 then (if k = 0 then (2, -1) else if k = 1 then (0, 1) else (0, -1))
  else if j = 1 then (if k = 0 then (0, 1) else if k = 1 then (0, -1) else (-2, 1))
  else if j = 2 then (if k = 0 then (0, -1) else if k = 1 then (2, -1) else (0, 1))
  else if j = 3 then (if k = 0 then (-2, 1) else if k = 1 then (0, 1) else (0, -1))
  else if j = 4 then (if k = 0 then (0, 1) else if k = 1 then (0, -1) else (2, -1))
  else (if k = 0 then (0, -1) else if k = 1 then (-2, 1) else (0, 1))

private theorem coordStepEven_eq_add_deltaStep (n m : ℤ) (k : ZMod 3) :
    coordStepEven n m k =
      (n + (deltaStep ((m + 2 * n : ℤ) : ZMod 6) k).1,
       m + (deltaStep ((m + 2 * n : ℤ) : ZMod 6) k).2) := by
  rw [coordStepEven_def, deltaStep]
  dsimp only
  split_ifs <;> ext <;> dsimp <;> ring

private theorem epsParity_add_eq_zmod6 {n : ℤ} (hn : Even n) (m dm : ℤ) :
    epsParity (m + dm) =
      if (((m + 2 * n : ℤ) : ZMod 6).val + dm) % 2 = 0 then 0 else 1 := by
  set j : ZMod 6 := ((m + 2 * n : ℤ) : ZMod 6)
  have hjv : ((j.val : ℤ) : ZMod 6) = j := by exact_mod_cast ZMod.natCast_zmod_val j
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
    (show ((m + 2 * n - (j.val : ℤ) : ℤ) : ZMod 6) = 0 by rw [Int.cast_sub, hjv, sub_self])
  obtain ⟨u, rfl⟩ := hn
  rw [show m + dm = ((j.val : ℤ) + dm) + 2 * (3 * q - 2 * u) by omega,
    epsParity_add_two_mul]
  simp only [epsParity_def, Int.even_iff]

private theorem epsParity_eq_zmod6 {n : ℤ} (hn : Even n) (m : ℤ) :
    epsParity m = if ((m + 2 * n : ℤ) : ZMod 6).val % 2 = 0 then 0 else 1 := by
  have h := epsParity_add_eq_zmod6 hn m 0
  simp only [add_zero] at h
  rw [h]
  split_ifs with h1 h2
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rfl

/-! ### Section 3.1 Lemma `tunnels1`: braids never stay in one tunnel -/

private def braidDelta (j0 : ZMod 6) (i k : ZMod 3) : ℤ × ℤ :=
  let d1 := deltaStep j0 i
  let j1 := j0 + (d1.2 + 2 * d1.1 : ℤ)
  let d2 := deltaStep j1 k
  let j2 := j1 + (d2.2 + 2 * d2.1 : ℤ)
  let d3 := deltaStep j2 i
  (d1.1 + d2.1 + d3.1, d1.2 + d2.2 + d3.2)

private def braidTunnelShifted (j0 : ZMod 6) (i k : ZMod 3) : Bool :=
  let d := braidDelta j0 i k
  let e0 : ℤ := if j0.val % 2 = 0 then 0 else 1
  let e3 : ℤ := if ((j0.val : ℤ) + d.2) % 2 = 0 then 0 else 1
  decide (d.1 ≠ 0 ∧ d.2 + e3 - e0 ≠ 0 ∧ d.1 + d.2 - e3 + e0 ≠ 0)

private theorem braidTunnelShifted_true :
    ∀ (j0 : ZMod 6) (i k : ZMod 3), i ≠ k → braidTunnelShifted j0 i k = true := by
  decide

/-- No alcove `w` lies in the same `γ`-tunnel as `w * s i * s j * s i` when `i ≠ j`
(`Shadows.tex`, Lemma `tunnels1`). -/
theorem not_sameTunnel_mul_braid {γ : E} (hγ : γ ∈ rootSystemPhi) {i j : ZMod 3}
    (hij : i ≠ j) (w : W) : ¬sameTunnel γ w (w * s i * s j * s i) := by
  obtain ⟨n, m, hn, rfl⟩ := exists_coordEven w
  set p1 := coordStepEven n m i
  set p2 := coordStepEven p1.1 p1.2 j
  set p3 := coordStepEven p2.1 p2.2 i
  have hn1 : Even p1.1 := coordStepEven_even hn m i
  have hn2 : Even p2.1 := coordStepEven_even hn1 p1.2 j
  have hn3 : Even p3.1 := coordStepEven_even hn2 p2.2 i
  have hmul : coordEven n m * s i * s j * s i = coordEven p3.1 p3.2 := by
    rw [coordEven_mul_s hn m i, coordEven_mul_s hn1 p1.2 j, coordEven_mul_s hn2 p2.2 i]
  set j0 : ZMod 6 := ((m + 2 * n : ℤ) : ZMod 6)
  have hp1 : p1 = (n + (deltaStep j0 i).1, m + (deltaStep j0 i).2) :=
    coordStepEven_eq_add_deltaStep n m i
  have hj1 : ((p1.2 + 2 * p1.1 : ℤ) : ZMod 6) =
      j0 + ((deltaStep j0 i).2 + 2 * (deltaStep j0 i).1 : ℤ) := by
    rw [hp1]; push_cast; simp only [j0]; push_cast; ring
  have hp2 : p2 = (p1.1 + (deltaStep (j0 + ((deltaStep j0 i).2 + 2 * (deltaStep j0 i).1 : ℤ))
      j).1, p1.2 + (deltaStep (j0 + ((deltaStep j0 i).2 + 2 * (deltaStep j0 i).1 : ℤ)) j).2) := by
    simpa only [hj1] using coordStepEven_eq_add_deltaStep p1.1 p1.2 j
  set j1 : ZMod 6 := j0 + ((deltaStep j0 i).2 + 2 * (deltaStep j0 i).1 : ℤ)
  have hj2 : ((p2.2 + 2 * p2.1 : ℤ) : ZMod 6) =
      j1 + ((deltaStep j1 j).2 + 2 * (deltaStep j1 j).1 : ℤ) := by
    rw [hp2]; push_cast; simp only [j1, ← hj1]; push_cast; ring
  have hp3 : p3 = (n + (braidDelta j0 i j).1, m + (braidDelta j0 i j).2) := by
    have h := coordStepEven_eq_add_deltaStep p2.1 p2.2 i
    rw [hj2] at h
    change coordStepEven p2.1 p2.2 i = _
    rw [h, hp2, hp1]
    ext <;> dsimp [braidDelta] <;> ring
  have hok := braidTunnelShifted_true j0 i j hij
  simp only [braidTunnelShifted, decide_eq_true_eq] at hok
  have he0 : epsParity m = if j0.val % 2 = 0 then 0 else 1 := epsParity_eq_zmod6 hn m
  have he3 : epsParity p3.2 = if ((j0.val : ℤ) + (braidDelta j0 i j).2) % 2 = 0 then 0 else 1 := by
    rw [hp3]; exact epsParity_add_eq_zmod6 hn m (braidDelta j0 i j).2
  rw [hmul]
  intro hsame
  rcases rootSystemPhi_cases hγ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [sameTunnel_alpha_coordEven_iff hn hn3] at hsame
    rw [he0, he3, hp3] at hsame; omega
  · rw [sameTunnel_neg, sameTunnel_alpha_coordEven_iff hn hn3] at hsame
    rw [he0, he3, hp3] at hsame; omega
  · rw [sameTunnel_beta_coordEven_iff hn hn3] at hsame
    rw [he0, he3, hp3] at hsame; omega
  · rw [sameTunnel_neg, sameTunnel_beta_coordEven_iff hn hn3] at hsame
    rw [he0, he3, hp3] at hsame; omega
  · rw [sameTunnel_alphaBeta_coordEven_iff hn hn3] at hsame
    rw [hp3] at hsame; omega
  · rw [sameTunnel_neg, sameTunnel_alphaBeta_coordEven_iff hn hn3] at hsame
    rw [hp3] at hsame; omega

/-! ### Section 5.2 Lemma `type`: alcove orientations and 6-fold type table -/

private noncomputable def signHom : W →* Multiplicative (ZMod 2) :=
  cs.lift ⟨fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2), by
    intro i j
    have h2 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
      rw [show (1 : ZMod 2) + 1 = 0 by decide]
    rw [h2, one_pow]⟩

private theorem signHom_simple (i : ZMod 3) :
    signHom (cs.simple i) = Multiplicative.ofAdd (1 : ZMod 2) := by
  rw [signHom]
  exact cs.lift_apply_simple _ i

private theorem signHom_wordProd (ω : List (ZMod 3)) :
    signHom (cs.wordProd ω) = Multiplicative.ofAdd (ω.length : ZMod 2) := by
  induction ω with
  | nil =>
    rw [cs.wordProd_nil, map_one, List.length_nil, Nat.cast_zero]
    rfl
  | cons a t ih =>
    rw [cs.wordProd_cons, map_mul, signHom_simple, ih, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    change Multiplicative.ofAdd ((1 : ZMod 2) + (t.length : ZMod 2)) =
      Multiplicative.ofAdd ((t.length : ZMod 2) + 1)
    rw [add_comm]

private theorem signHom_eq (w : W) :
    signHom w = Multiplicative.ofAdd (cs.length w : ZMod 2) := by
  obtain ⟨ω, hred, rfl⟩ := cs.exists_isReduced w
  rw [signHom_wordProd, hred.eq]

/-- An even-coordinate alcove `(n, m)` is downwards facing iff `m` is even. -/
theorem isDownwardsFacing_coordEven_iff {n : ℤ} (hn : Even n) (m : ℤ) :
    IsDownwardsFacing (coordEven n m) ↔ Even m := by
  rw [isDownwardsFacing_iff, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  have h1 : ((cs.length (coordEven n m) : ZMod 2) = 0) ↔
      signHom (coordEven n m) = 1 := by
    rw [signHom_eq]
    exact Iff.rfl
  have h2 : signHom (coordEven n m) =
      Multiplicative.ofAdd ((coordEvenWord n m).length : ZMod 2) := by
    rw [coordEven_def, signHom_wordProd]
  rw [h1, h2]
  change ((coordEvenWord n m).length : ZMod 2) = 0 ↔ Even m
  rw [ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
  have hlen : (coordEvenWord n m).length = n.natAbs + m.natAbs := by
    by_cases hn0 : 0 ≤ n <;> by_cases hm0 : 0 ≤ m <;>
      simp [coordEvenWord_def, hn0, hm0] <;> omega
  have hev_natAbs : ∀ k : ℤ, Even k.natAbs ↔ Even k := fun k ↦ by
    rcases Int.natAbs_eq k with h | h <;>
      [rw [← Int.even_natCast, ← h]; rw [← Int.even_natCast, ← neg_eq_iff_eq_neg.mpr h, even_neg]]
  simp [hlen, Nat.even_add, hev_natAbs, hn]

/-- An even-coordinate alcove `(n, m)` is upwards facing iff `m` is odd. -/
theorem isUpwardsFacing_coordEven_iff {n : ℤ} (hn : Even n) (m : ℤ) :
    IsUpwardsFacing (coordEven n m) ↔ Odd m := by
  rw [isUpwardsFacing_iff_not_isDownwardsFacing, isDownwardsFacing_coordEven_iff hn m,
    Int.not_even_iff_odd]

/-- The 6-entry alcove-type table `(down, k_{α+β}, k_β, k_α)` matching the panel diagram in
Section 5.2. -/
def alcoveTypeTable (j : ZMod 6) : Bool × ZMod 3 × ZMod 3 × ZMod 3 :=
  if j = 0 then (true, 0, 1, 2)
  else if j = 1 then (false, 2, 1, 0)
  else if j = 2 then (true, 1, 2, 0)
  else if j = 3 then (false, 0, 2, 1)
  else if j = 4 then (true, 2, 0, 1)
  else (false, 1, 0, 2)

/-- Unfolding lemma for `alcoveTypeTable`. -/
theorem alcoveTypeTable_def (j : ZMod 6) :
    alcoveTypeTable j =
      if j = 0 then (true, 0, 1, 2)
      else if j = 1 then (false, 2, 1, 0)
      else if j = 2 then (true, 1, 2, 0)
      else if j = 3 then (false, 0, 2, 1)
      else if j = 4 then (true, 2, 0, 1)
      else (false, 1, 0, 2) := by
  rfl

@[simp]
theorem alcoveTypeTable_zero : alcoveTypeTable 0 = (true, 0, 1, 2) := by decide

@[simp]
theorem alcoveTypeTable_one : alcoveTypeTable 1 = (false, 2, 1, 0) := by decide

@[simp]
theorem alcoveTypeTable_two : alcoveTypeTable 2 = (true, 1, 2, 0) := by decide

@[simp]
theorem alcoveTypeTable_three : alcoveTypeTable 3 = (false, 0, 2, 1) := by decide

@[simp]
theorem alcoveTypeTable_four : alcoveTypeTable 4 = (true, 2, 0, 1) := by decide

@[simp]
theorem alcoveTypeTable_five : alcoveTypeTable 5 = (false, 1, 0, 2) := by decide

/-- Geometric characterization of alcove type `j : ZMod 6`: orientation and panel orthogonality
to `α - β`, `2α + β`, and `α + 2β`. -/
noncomputable def HasAlcoveType (w : W) (j : ZMod 6) : Prop :=
  (if (alcoveTypeTable j).1 then IsDownwardsFacing w else IsUpwardsFacing w) ∧
  inner ℝ (barycenter (w * s (alcoveTypeTable j).2.1) - barycenter w) (rootAlpha - rootBeta) = 0 ∧
  inner ℝ (barycenter (w * s (alcoveTypeTable j).2.2.1) - barycenter w)
    ((2 : ℝ) • rootAlpha + rootBeta) = 0 ∧
  inner ℝ (barycenter (w * s (alcoveTypeTable j).2.2.2) - barycenter w)
    (rootAlpha + (2 : ℝ) • rootBeta) = 0

/-- Unfolding lemma for `HasAlcoveType`. -/
theorem hasAlcoveType_def (w : W) (j : ZMod 6) :
    HasAlcoveType w j ↔
      (if (alcoveTypeTable j).1 then IsDownwardsFacing w else IsUpwardsFacing w) ∧
      inner ℝ (barycenter (w * s (alcoveTypeTable j).2.1) - barycenter w)
        (rootAlpha - rootBeta) = 0 ∧
      inner ℝ (barycenter (w * s (alcoveTypeTable j).2.2.1) - barycenter w)
        ((2 : ℝ) • rootAlpha + rootBeta) = 0 ∧
      inner ℝ (barycenter (w * s (alcoveTypeTable j).2.2.2) - barycenter w)
        (rootAlpha + (2 : ℝ) • rootBeta) = 0 := by
  rfl

private def stepDiffInt (j : ZMod 6) (k : ZMod 3) : ℤ × ℤ × ℤ :=
  let d := deltaStep j k
  let de : ℤ := if j.val % 2 = 0 then 1 else -1
  (2 * d.1 + d.2 - de, -(d.1 + 2 * d.2), -d.1 + d.2 + de)

private theorem deltaStep_snd_pm_one :
    ∀ (j : ZMod 6) (k : ZMod 3), (deltaStep j k).2 = 1 ∨ (deltaStep j k).2 = -1 := by
  decide

private theorem six_smul_barycenter_mul_s_sub {n : ℤ} (hn : Even n) (m : ℤ) (k : ZMod 3) :
    let d := stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) k
    6 * (barycenter (coordEven n m * s k) - barycenter (coordEven n m)).1.ofLp 0 = d.1 ∧
    6 * (barycenter (coordEven n m * s k) - barycenter (coordEven n m)).1.ofLp 1 = d.2.1 ∧
    6 * (barycenter (coordEven n m * s k) - barycenter (coordEven n m)).1.ofLp 2 = d.2.2 := by
  set j : ZMod 6 := ((m + 2 * n : ℤ) : ZMod 6)
  set p := coordStepEven n m k
  have hp : p = (n + (deltaStep j k).1, m + (deltaStep j k).2) :=
    coordStepEven_eq_add_deltaStep n m k
  have hn' : Even p.1 := coordStepEven_even hn m k
  have hdm := deltaStep_snd_pm_one j k
  have hep0 : epsParity m = if j.val % 2 = 0 then 0 else 1 := epsParity_eq_zmod6 hn m
  have hep1 : epsParity p.2 = 1 - epsParity m := by
    rw [hp]
    dsimp only
    rcases hdm with h | h <;> rw [h]
    · by_cases hm : Even m <;> simp [epsParity_def, hm]
    · by_cases hm : Even m <;>
        simp [epsParity_def, hm, Int.even_add, show ¬Even (-1 : ℤ) by decide]
  have hde : (if j.val % 2 = 0 then (1 : ℤ) else -1) = 1 - 2 * epsParity m := by
    rw [hep0]; split_ifs <;> ring
  have hb0 := barycenter_coordEven_coords hn m
  have hb1 := barycenter_coordEven_coords hn' p.2
  rw [coordEven_mul_s hn m k]
  change _ ∧ _ ∧ _
  have hsub0 : (barycenter (coordEven p.1 p.2) - barycenter (coordEven n m)).1.ofLp 0 =
      (barycenter (coordEven p.1 p.2)).1.ofLp 0 - (barycenter (coordEven n m)).1.ofLp 0 := rfl
  have hsub1 : (barycenter (coordEven p.1 p.2) - barycenter (coordEven n m)).1.ofLp 1 =
      (barycenter (coordEven p.1 p.2)).1.ofLp 1 - (barycenter (coordEven n m)).1.ofLp 1 := rfl
  have hsub2 : (barycenter (coordEven p.1 p.2) - barycenter (coordEven n m)).1.ofLp 2 =
      (barycenter (coordEven p.1 p.2)).1.ofLp 2 - (barycenter (coordEven n m)).1.ofLp 2 := rfl
  have hp1 : (p.1 : ℝ) = (n : ℝ) + (deltaStep j k).1 := by
    exact_mod_cast congrArg Prod.fst hp
  have hp2 : (p.2 : ℝ) = (m : ℝ) + (deltaStep j k).2 := by
    exact_mod_cast congrArg Prod.snd hp
  have hep1R : (epsParity p.2 : ℝ) = 1 - (epsParity m : ℝ) := by exact_mod_cast hep1
  have hdeR : (if j.val % 2 = 0 then (1 : ℝ) else -1) = 1 - 2 * (epsParity m : ℝ) := by
    exact_mod_cast hde
  rw [hsub0, hsub1, hsub2]
  dsimp only [stepDiffInt]
  push_cast
  rw [hdeR]
  exact ⟨by linarith [hb0.1, hb1.1], by linarith [hb0.2.1, hb1.2.1],
    by linarith [hb0.2.2, hb1.2.2]⟩

private def stepOrthCheck (j0 : ZMod 6) (k : ZMod 3) (v0 v1 v2 : ℤ) : Bool :=
  let d := stepDiffInt j0 k
  decide (d.1 * v0 + d.2.1 * v1 + d.2.2 * v2 = 0)

private theorem alcoveTypeTable_ok_iff : ∀ (j0 j : ZMod 6),
    ((alcoveTypeTable j).1 == (j0.val % 2 == 0) &&
      stepOrthCheck j0 (alcoveTypeTable j).2.1 1 (-2) 1 &&
      stepOrthCheck j0 (alcoveTypeTable j).2.2.1 2 (-1) (-1) &&
      stepOrthCheck j0 (alcoveTypeTable j).2.2.2 1 1 (-2)) = decide (j = j0) := by
  decide

private theorem inner_barycenter_mul_s_eq_zero_iff {n : ℤ} (hn : Even n) (m : ℤ) (k : ZMod 3)
    (v : E) (v0 v1 v2 : ℤ)
    (hv : v.1.ofLp 0 = v0 ∧ v.1.ofLp 1 = v1 ∧ v.1.ofLp 2 = v2) :
    inner ℝ (barycenter (coordEven n m * s k) - barycenter (coordEven n m)) v = 0 ↔
      stepOrthCheck ((m + 2 * n : ℤ) : ZMod 6) k v0 v1 v2 = true := by
  have hs := six_smul_barycenter_mul_s_sub hn m k
  dsimp only at hs
  rw [show inner ℝ (barycenter (coordEven n m * s k) - barycenter (coordEven n m)) v = 0 ↔
      6 * inner ℝ (barycenter (coordEven n m * s k) - barycenter (coordEven n m)) v = 0 by
    constructor <;> intro h <;> linarith]
  rw [inner_E_eq, hv.1, hv.2.1, hv.2.2]
  have hmul : 6 * ((barycenter (coordEven n m * s k) - barycenter (coordEven n m)).1.ofLp 0 *
      (v0 : ℝ) +
      (barycenter (coordEven n m * s k) - barycenter (coordEven n m)).1.ofLp 1 * (v1 : ℝ) +
      (barycenter (coordEven n m * s k) - barycenter (coordEven n m)).1.ofLp 2 * (v2 : ℝ)) =
      (stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) k).1 * (v0 : ℝ) +
      (stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) k).2.1 * (v1 : ℝ) +
      (stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) k).2.2 * (v2 : ℝ) := by
    have h0 := congrArg (· * (v0 : ℝ)) hs.1
    have h1 := congrArg (· * (v1 : ℝ)) hs.2.1
    have h2 := congrArg (· * (v2 : ℝ)) hs.2.2
    linarith
  rw [hmul, stepOrthCheck, decide_eq_true_eq]
  exact_mod_cast Iff.rfl

private theorem orth_vec_coords :
    ((rootAlpha - rootBeta).1.ofLp 0 = (1 : ℤ) ∧
      (rootAlpha - rootBeta).1.ofLp 1 = (-2 : ℤ) ∧
      (rootAlpha - rootBeta).1.ofLp 2 = (1 : ℤ)) ∧
    (((2 : ℝ) • rootAlpha + rootBeta).1.ofLp 0 = (2 : ℤ) ∧
      ((2 : ℝ) • rootAlpha + rootBeta).1.ofLp 1 = (-1 : ℤ) ∧
      ((2 : ℝ) • rootAlpha + rootBeta).1.ofLp 2 = (-1 : ℤ)) ∧
    ((rootAlpha + (2 : ℝ) • rootBeta).1.ofLp 0 = (1 : ℤ) ∧
      (rootAlpha + (2 : ℝ) • rootBeta).1.ofLp 1 = (1 : ℤ) ∧
      (rootAlpha + (2 : ℝ) • rootBeta).1.ofLp 2 = (-2 : ℤ)) := by
  have ha := rootAlpha_coords
  have hb := rootBeta_coords
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
    norm_num <;> linarith [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

/-- Characterization of `HasAlcoveType (coordEven n m) j` for even `n`: `j ≡ m + 2n (mod 6)`
(`Shadows.tex`, Lemma `type`). -/
theorem hasAlcoveType_coordEven_iff {n : ℤ} (hn : Even n) (m : ℤ) (j : ZMod 6) :
    HasAlcoveType (coordEven n m) j ↔ j = ((m + 2 * n : ℤ) : ZMod 6) := by
  set j0 : ZMod 6 := ((m + 2 * n : ℤ) : ZMod 6)
  have horient : (if (alcoveTypeTable j).1 then IsDownwardsFacing (coordEven n m)
      else IsUpwardsFacing (coordEven n m)) ↔
      ((alcoveTypeTable j).1 == (j0.val % 2 == 0)) = true := by
    have hev : Even m ↔ j0.val % 2 = 0 := by
      have h := epsParity_eq_zmod6 hn m
      change epsParity m = if j0.val % 2 = 0 then 0 else 1 at h
      by_cases hm : Even m
      · simp only [epsParity_def, hm, ↓reduceIte] at h
        by_cases hj : j0.val % 2 = 0
        · simp [hm, hj]
        · simp [hj] at h
      · simp only [epsParity_def, hm, ↓reduceIte] at h
        by_cases hj : j0.val % 2 = 0
        · simp [hj] at h
        · simp [hm, hj]
    have hmod := Nat.mod_two_eq_zero_or_one j0.val
    cases hb : (alcoveTypeTable j).1
    · simp only [Bool.false_eq_true, ↓reduceIte, isUpwardsFacing_coordEven_iff hn m,
        ← Int.not_even_iff_odd, hev]
      rcases hmod with hmod | hmod <;> simp [hmod]
    · simp only [↓reduceIte, isDownwardsFacing_coordEven_iff hn m, hev]
      rcases hmod with hmod | hmod <;> simp [hmod]
  have h1 := inner_barycenter_mul_s_eq_zero_iff hn m (alcoveTypeTable j).2.1
    (rootAlpha - rootBeta) 1 (-2) 1 orth_vec_coords.1
  have h2 := inner_barycenter_mul_s_eq_zero_iff hn m (alcoveTypeTable j).2.2.1
    ((2 : ℝ) • rootAlpha + rootBeta) 2 (-1) (-1) orth_vec_coords.2.1
  have h3 := inner_barycenter_mul_s_eq_zero_iff hn m (alcoveTypeTable j).2.2.2
    (rootAlpha + (2 : ℝ) • rootBeta) 1 1 (-2) orth_vec_coords.2.2
  rw [hasAlcoveType_def, horient, h1, h2, h3]
  have hok := alcoveTypeTable_ok_iff j0 j
  rw [← decide_eq_true_eq (p := j = j0), ← hok]
  dsimp only [j0]
  simp only [Bool.and_eq_true, and_assoc]

/-- Alcove type formula when `n ≡ 0 (mod 6)`: `j ≡ m (mod 6)`. -/
theorem hasAlcoveType_coordEven_mod6_zero {n : ℤ} (hn : n % 6 = 0) (m : ℤ) (j : ZMod 6) :
    HasAlcoveType (coordEven n m) j ↔ j = (m : ZMod 6) := by
  have hev : Even n := ⟨n / 2, by omega⟩
  rw [hasAlcoveType_coordEven_iff hev m j]
  have h : ((m + 2 * n : ℤ) : ZMod 6) = (m : ZMod 6) := by
    rw [show m + 2 * n = m + 6 * (n / 3) by omega]
    push_cast
    rw [show (6 : ZMod 6) = 0 by decide, zero_mul, add_zero]
  rw [h]

/-- Alcove type formula when `n ≡ 2 (mod 6)`: `j ≡ m + 4 (mod 6)`. -/
theorem hasAlcoveType_coordEven_mod6_two {n : ℤ} (hn : n % 6 = 2) (m : ℤ) (j : ZMod 6) :
    HasAlcoveType (coordEven n m) j ↔ j = ((m + 4 : ℤ) : ZMod 6) := by
  have hev : Even n := ⟨n / 2, by omega⟩
  rw [hasAlcoveType_coordEven_iff hev m j]
  have h : ((m + 2 * n : ℤ) : ZMod 6) = ((m + 4 : ℤ) : ZMod 6) := by
    rw [show m + 2 * n = (m + 4) + 6 * ((n - 2) / 3) by omega]
    push_cast
    rw [show (6 : ZMod 6) = 0 by decide, zero_mul, add_zero]
  rw [h]

/-- Alcove type formula when `n ≡ 4 (mod 6)`: `j ≡ m + 2 (mod 6)`. -/
theorem hasAlcoveType_coordEven_mod6_four {n : ℤ} (hn : n % 6 = 4) (m : ℤ) (j : ZMod 6) :
    HasAlcoveType (coordEven n m) j ↔ j = ((m + 2 : ℤ) : ZMod 6) := by
  have hev : Even n := ⟨n / 2, by omega⟩
  rw [hasAlcoveType_coordEven_iff hev m j]
  have h : ((m + 2 * n : ℤ) : ZMod 6) = ((m + 2 : ℤ) : ZMod 6) := by
    rw [show m + 2 * n = (m + 2) + 6 * ((n - 4) / 3 + 1) by omega]
    push_cast
    rw [show (6 : ZMod 6) = 0 by decide, zero_mul, add_zero]
  rw [h]

/-! ### Section 5.3 Channels, boundary consistency, and unique intersections -/

/-- The subgroup of `Ã₂` generated by affine reflections across hyperplanes `H_{γ, k}` (`k : ℤ`).
-/
noncomputable def channelSubgroup (γ : E) : Subgroup W :=
  Subgroup.closure {r : W | ∃ k : ℤ, (toAffineWeyl r).1 = affineRefl γ k}

/-- Unfolding lemma for `channelSubgroup`. -/
theorem channelSubgroup_def (γ : E) :
    channelSubgroup γ = Subgroup.closure {r : W | ∃ k : ℤ, (toAffineWeyl r).1 = affineRefl γ k} :=
  by rfl

/-- An element whose Euclidean realization is `affineRefl γ k` belongs to `channelSubgroup γ`. -/
theorem mem_channelSubgroup_of_eq_affineRefl {γ : E} {r : W} {k : ℤ}
    (h : (toAffineWeyl r).1 = affineRefl γ k) : r ∈ channelSubgroup γ :=
  Subgroup.subset_closure ⟨k, h⟩

private theorem affineRefl_neg_loc (γ : E) (k : ℤ) : affineRefl (-γ) k = affineRefl γ (-k) := by
  apply AffineEquiv.ext
  intro x
  simp only [affineRefl_apply, coroot_def, inner_neg_right, inner_neg_left, neg_neg, smul_neg,
    Int.cast_neg]
  module

/-- Replacing `γ` by `-γ` does not change `channelSubgroup γ`. -/
theorem channelSubgroup_neg (γ : E) : channelSubgroup (-γ) = channelSubgroup γ := by
  simp only [channelSubgroup_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by rwa [affineRefl_neg_loc] at hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨-k, by rw [affineRefl_neg_loc, neg_neg, hk]⟩⟩

private theorem affineRefl_one_mul_zero_loc (γ : E) :
    affineRefl γ 1 * affineRefl γ 0 = AffineEquiv.constVAdd ℝ E (coroot γ) := by
  apply AffineEquiv.ext
  intro x
  change affineRefl γ 1 (affineRefl γ 0 x) = coroot γ + x
  by_cases hγ : γ = 0
  · subst hγ
    simp [affineRefl_apply, coroot_def]
  · have hpos : inner ℝ γ γ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hγ)
    have hcor : inner ℝ (coroot γ) γ = 2 := by
      rw [coroot_def]
      simp only [real_inner_smul_left]
      field_simp [hpos]
    rw [affineRefl_apply, affineRefl_apply, inner_sub_left]
    simp only [real_inner_smul_left, hcor, Int.cast_zero, sub_zero, Int.cast_one]
    have hcoef : inner ℝ x γ - inner ℝ x γ * 2 - 1 = -(inner ℝ x γ + 1) := by ring
    rw [hcoef]
    module

private theorem zpow_constVAdd_loc (v : E) (k : ℤ) (x : E) :
    ((AffineEquiv.constVAdd ℝ E v) ^ k) x = (k : ℝ) • v + x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, AffineEquiv.coe_mul, Function.comp_apply,
      AffineEquiv.constVAdd_apply, vadd_eq_add, ih]
    push_cast
    module
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-n : ℤ) (-1), zpow_add, zpow_neg_one, AffineEquiv.coe_mul,
      Function.comp_apply]
    have hinv : ((AffineEquiv.constVAdd ℝ E v)⁻¹) ((AffineEquiv.constVAdd ℝ E v ^ (-n : ℤ)) x) =
        -v + (AffineEquiv.constVAdd ℝ E v ^ (-n : ℤ)) x := by
      apply (AffineEquiv.constVAdd ℝ E v).injective
      change v + _ = v + (-v + _)
      have hc : (AffineEquiv.constVAdd ℝ E v)
          ((AffineEquiv.constVAdd ℝ E v)⁻¹ ((AffineEquiv.constVAdd ℝ E v ^ (-n : ℤ)) x)) =
          (AffineEquiv.constVAdd ℝ E v ^ (-n : ℤ)) x :=
        AffineEquiv.apply_symm_apply _ _
      simp only [AffineEquiv.constVAdd_apply, vadd_eq_add] at hc
      rw [hc]
      abel
    rw [hinv, ih]
    push_cast
    module

private theorem zpow_constVAdd_eq (v : E) (k : ℤ) :
    (AffineEquiv.constVAdd ℝ E v) ^ k = AffineEquiv.constVAdd ℝ E ((k : ℝ) • v) := by
  apply AffineEquiv.ext
  intro x
  rw [zpow_constVAdd_loc]
  rfl

private theorem affineRefl_eq_zpow_mul_zero_loc (γ : E) (k : ℤ) :
    affineRefl γ k = (affineRefl γ 1 * affineRefl γ 0) ^ k * affineRefl γ 0 := by
  apply AffineEquiv.ext
  intro x
  rw [affineRefl_one_mul_zero_loc, AffineEquiv.coe_mul, Function.comp_apply, zpow_constVAdd_loc]
  simp only [affineRefl_apply, Int.cast_zero, sub_zero, sub_smul]
  abel

private theorem affineRefl_zero_conj_constVAdd (γ : E) (k : ℤ) :
    affineRefl γ 0 * AffineEquiv.constVAdd ℝ E ((k : ℝ) • coroot γ) =
      AffineEquiv.constVAdd ℝ E ((-k : ℤ) • coroot γ) * affineRefl γ 0 := by
  apply AffineEquiv.ext
  intro x
  simp only [AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.constVAdd_apply, vadd_eq_add,
    affineRefl_apply, Int.cast_zero, sub_zero]
  by_cases hγ : γ = 0
  · subst hγ
    simp [coroot_def]
  · have hpos : inner ℝ γ γ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hγ)
    have hcor : inner ℝ (coroot γ) γ = 2 := by
      rw [coroot_def]
      simp only [real_inner_smul_left]
      field_simp [hpos]
    rw [inner_add_left]
    simp only [real_inner_smul_left, hcor]
    module

/-- Every element `g ∈ channelSubgroup γ` acts on `E` either as a translation by `(k : ℝ) • γ^∨`
or as an affine reflection `affineRefl γ k`. -/
theorem mem_channelSubgroup_toAffineWeyl {γ : E} {g : W} (hg : g ∈ channelSubgroup γ) :
    (∃ k : ℤ, (toAffineWeyl g).1 = AffineEquiv.constVAdd ℝ E ((k : ℝ) • coroot γ)) ∨
    (∃ k : ℤ, (toAffineWeyl g).1 = affineRefl γ k) := by
  have hconj (k : ℤ) :
      affineRefl γ 0 * AffineEquiv.constVAdd ℝ E ((k : ℝ) • coroot γ) =
        AffineEquiv.constVAdd ℝ E (((-k : ℤ) : ℝ) • coroot γ) * affineRefl γ 0 := by
    simpa [Int.cast_smul_eq_zsmul] using affineRefl_zero_conj_constVAdd γ k
  have hadd (a b : ℤ) :
      AffineEquiv.constVAdd ℝ E ((a : ℝ) • coroot γ) *
          AffineEquiv.constVAdd ℝ E ((b : ℝ) • coroot γ) =
        AffineEquiv.constVAdd ℝ E (((a + b : ℤ) : ℝ) • coroot γ) := by
    rw [← zpow_constVAdd_eq, ← zpow_constVAdd_eq, ← zpow_constVAdd_eq, zpow_add]
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact Or.inr hx
  | one =>
    left
    refine ⟨0, ?_⟩
    ext x
    simp
  | mul x y _ _ ihx ihy =>
    rw [map_mul, Subgroup.coe_mul]
    rcases ihx with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases ihy with ⟨b, hb⟩ | ⟨b, hb⟩ <;> rw [ha, hb]
    · exact Or.inl ⟨a + b, hadd a b⟩
    · rw [affineRefl_eq_zpow_mul_zero_loc γ b, affineRefl_one_mul_zero_loc, zpow_constVAdd_eq,
        ← mul_assoc, hadd, ← zpow_constVAdd_eq, ← affineRefl_one_mul_zero_loc,
        ← affineRefl_eq_zpow_mul_zero_loc]
      exact Or.inr ⟨a + b, rfl⟩
    · rw [affineRefl_eq_zpow_mul_zero_loc γ a, affineRefl_one_mul_zero_loc, zpow_constVAdd_eq,
        mul_assoc, hconj b, ← mul_assoc, hadd, ← zpow_constVAdd_eq,
        ← affineRefl_one_mul_zero_loc, ← affineRefl_eq_zpow_mul_zero_loc]
      exact Or.inr ⟨a + -b, rfl⟩
    · rw [affineRefl_eq_zpow_mul_zero_loc γ a, affineRefl_eq_zpow_mul_zero_loc γ b,
        affineRefl_one_mul_zero_loc, zpow_constVAdd_eq, zpow_constVAdd_eq, mul_assoc,
        ← mul_assoc (affineRefl γ 0), hconj b, mul_assoc (AffineEquiv.constVAdd ℝ E _),
        affineRefl_mul_self, mul_one, hadd]
      exact Or.inl ⟨a + -b, rfl⟩
  | inv x _ ihx =>
    rw [map_inv, Subgroup.coe_inv]
    rcases ihx with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [ha, ← zpow_constVAdd_eq, ← zpow_neg, zpow_constVAdd_eq]
      exact Or.inl ⟨-a, by simp⟩
    · rw [ha, inv_eq_iff_mul_eq_one.mpr (affineRefl_mul_self γ a)]
      exact Or.inr ⟨a, rfl⟩

private theorem affineRefl_mem_toAffineWeyl_channelSubgroup {γ : E} (hγ : γ ∈ rootSystemPhi)
    (k : ℤ) : ∃ r ∈ channelSubgroup γ, (toAffineWeyl r).1 = affineRefl γ k := by
  obtain ⟨r, hr⟩ := toAffineWeyl_surjective ⟨affineRefl γ k, affineRefl_mem_affineWeylGroupA2 hγ k⟩
  have hreq : (toAffineWeyl r).1 = affineRefl γ k := congrArg Subtype.val hr
  exact ⟨r, mem_channelSubgroup_of_eq_affineRefl hreq, hreq⟩

private theorem constVAdd_coroot_mem_toAffineWeyl_channelSubgroup {γ : E} (hγ : γ ∈ rootSystemPhi)
    (k : ℤ) :
    ∃ g ∈ channelSubgroup γ,
      (toAffineWeyl g).1 = AffineEquiv.constVAdd ℝ E ((k : ℝ) • coroot γ) := by
  obtain ⟨r0, hr0, heq0⟩ := affineRefl_mem_toAffineWeyl_channelSubgroup hγ 0
  obtain ⟨r1, hr1, heq1⟩ := affineRefl_mem_toAffineWeyl_channelSubgroup hγ 1
  refine ⟨(r1 * r0) ^ k, (channelSubgroup γ).zpow_mem ((channelSubgroup γ).mul_mem hr1 hr0) k, ?_⟩
  rw [map_zpow, map_mul, Subgroup.coe_zpow, Subgroup.coe_mul, heq1, heq0,
    affineRefl_one_mul_zero_loc, zpow_constVAdd_eq]

/-- Complete characterization of `channelSubgroup γ` for `γ ∈ Φ`. -/
theorem mem_channelSubgroup_iff_of_mem_rootSystemPhi {γ : E} (hγ : γ ∈ rootSystemPhi) {g : W} :
    g ∈ channelSubgroup γ ↔
      (∃ k : ℤ, (toAffineWeyl g).1 = AffineEquiv.constVAdd ℝ E ((k : ℝ) • coroot γ)) ∨
      (∃ k : ℤ, (toAffineWeyl g).1 = affineRefl γ k) := by
  refine ⟨mem_channelSubgroup_toAffineWeyl, ?_⟩
  rintro (⟨k, hk⟩ | ⟨k, hk⟩)
  · obtain ⟨g', hg', hgk⟩ := constVAdd_coroot_mem_toAffineWeyl_channelSubgroup hγ k
    have heq : g = g' := toAffineWeyl_injective (Subtype.ext (hk.trans hgk.symm))
    rwa [heq]
  · exact mem_channelSubgroup_of_eq_affineRefl hk

/-- The `γ`-channel containing `w`: the orbit `{x | x * w⁻¹ ∈ channelSubgroup γ}`. -/
noncomputable def gammaChannel (γ : E) (w : W) : Set W :=
  {x | x * w⁻¹ ∈ channelSubgroup γ}

/-- Unfolding lemma for `gammaChannel`. -/
theorem gammaChannel_def (γ : E) (w : W) :
    gammaChannel γ w = {x | x * w⁻¹ ∈ channelSubgroup γ} := by
  rfl

/-- Membership characterization for `gammaChannel`. -/
@[simp]
theorem mem_gammaChannel_iff {γ : E} {w x : W} :
    x ∈ gammaChannel γ w ↔ x * w⁻¹ ∈ channelSubgroup γ := by
  rfl

/-- Every alcove belongs to its own `γ`-channel. -/
theorem mem_gammaChannel_self (γ : E) (w : W) : w ∈ gammaChannel γ w := by
  simp [mem_gammaChannel_iff]

/-- Replacing `γ` by `-γ` does not change `gammaChannel γ w`. -/
theorem gammaChannel_neg (γ : E) (w : W) : gammaChannel (-γ) w = gammaChannel γ w := by
  ext x
  simp [mem_gammaChannel_iff, channelSubgroup_neg]

/-- Two alcoves `u, v ∈ Ã₂` lie in the same `γ`-channel (`v ∈ gammaChannel γ u`). -/
def sameChannel (γ : E) (u v : W) : Prop :=
  v ∈ gammaChannel γ u

/-- Unfolding lemma for `sameChannel`. -/
theorem sameChannel_def (γ : E) (u v : W) :
    sameChannel γ u v ↔ v ∈ gammaChannel γ u := by
  rfl

/-- `sameChannel γ` is reflexive. -/
theorem sameChannel_refl (γ : E) (w : W) : sameChannel γ w w :=
  mem_gammaChannel_self γ w

/-- `sameChannel γ` is symmetric. -/
theorem sameChannel_symm {γ : E} {u v : W} (h : sameChannel γ u v) : sameChannel γ v u := by
  rw [sameChannel_def, mem_gammaChannel_iff] at h ⊢
  simpa using (channelSubgroup γ).inv_mem h

/-- `sameChannel γ` is transitive. -/
theorem sameChannel_trans {γ : E} {u v w : W} (h1 : sameChannel γ u v)
    (h2 : sameChannel γ v w) : sameChannel γ u w := by
  rw [sameChannel_def, mem_gammaChannel_iff] at h1 h2 ⊢
  simpa [mul_assoc] using (channelSubgroup γ).mul_mem h2 h1

/-- Replacing `γ` by `-γ` does not change `sameChannel γ`. -/
theorem sameChannel_neg (γ : E) (u v : W) : sameChannel (-γ) u v ↔ sameChannel γ u v := by
  simp [sameChannel_def, gammaChannel_neg]

private theorem inner_perp_invariant_of_mem_channelSubgroup {γ γ' : E}
    (hperp : inner ℝ γ' γ = 0) {g : W} (hg : g ∈ channelSubgroup γ) (y : E) :
    inner ℝ ((toAffineWeyl g).1 y) γ' = inner ℝ y γ' := by
  have hcor : inner ℝ (coroot γ) γ' = 0 := by
    rw [coroot_def, inner_smul_left, RCLike.conj_to_real, real_inner_comm γ' γ, hperp, mul_zero]
  rcases mem_channelSubgroup_toAffineWeyl hg with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk]
  · simp [AffineEquiv.constVAdd_apply, inner_add_left, inner_smul_left, hcor]
  · simp [affineRefl_apply, inner_sub_left, inner_smul_left, hcor]

private theorem stepDiffInt_basis : ∀ j0 : ZMod 6,
    (stepDiffInt j0 0).1 + (stepDiffInt j0 1).1 + (stepDiffInt j0 2).1 = 0 ∧
    (stepDiffInt j0 0).2.1 + (stepDiffInt j0 1).2.1 + (stepDiffInt j0 2).2.1 = 0 ∧
    (stepDiffInt j0 0).2.2 + (stepDiffInt j0 1).2.2 + (stepDiffInt j0 2).2.2 = 0 ∧
    (∃ k : ZMod 3, stepDiffInt j0 k = (2, 0, -2) ∨ stepDiffInt j0 k = (-2, 0, 2)) ∧
    (∃ k : ZMod 3, stepDiffInt j0 k = (0, 2, -2) ∨ stepDiffInt j0 k = (0, -2, 2)) ∧
    (∃ k : ZMod 3, stepDiffInt j0 k = (2, -2, 0) ∨ stepDiffInt j0 k = (-2, 2, 0)) := by
  decide

private theorem step_barycenter_eq_root {n : ℤ} (hn : Even n) (m : ℤ) (k : ZMod 3)
    (r : E) (a b c : ℤ) (hr : r.1.ofLp 0 = a ∧ r.1.ofLp 1 = b ∧ r.1.ofLp 2 = c)
    (hd : stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) k = (2 * a, 2 * b, 2 * c) ∨
      stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) k = (-2 * a, -2 * b, -2 * c)) :
    (3 : ℝ) • (barycenter (coordEven n m * s k) - barycenter (coordEven n m)) = r ∨
      (3 : ℝ) • (barycenter (coordEven n m * s k) - barycenter (coordEven n m)) = -r := by
  have hs := six_smul_barycenter_mul_s_sub hn m k
  rcases hd with h | h <;> rw [h] at hs <;> dsimp only at hs <;>
    simp only [Submodule.coe_sub, PiLp.sub_apply] at hs <;> push_cast at hs
  · left
    apply E_ext <;> simp only [PiLp.smul_apply, smul_eq_mul, Submodule.coe_smul,
      Submodule.coe_sub, PiLp.sub_apply] <;>
      linarith [hs.1, hs.2.1, hs.2.2, hr.1, hr.2.1, hr.2.2]
  · right
    apply E_ext <;> simp only [PiLp.smul_apply, smul_eq_mul, Submodule.coe_smul,
      Submodule.coe_sub, PiLp.sub_apply, Submodule.coe_neg, PiLp.neg_apply] <;>
      linarith [hs.1, hs.2.1, hs.2.2, hr.1, hr.2.1, hr.2.2]

private theorem inner_root_ne_zero_of_perp {γ γ' : E} (hγ : γ ∈ rootSystemPhi)
    (hperp : inner ℝ γ' γ = 0) (hne : γ' ≠ 0) :
    (∀ r ∈ rootSystemPhi, r ≠ γ → r ≠ -γ → inner ℝ r γ' ≠ 0) := by
  intro r hr h1 h2 hzero
  have hzero' : inner ℝ γ' r = 0 := by rw [real_inner_comm]; exact hzero
  have hαβ : inner ℝ γ' rootAlpha = 0 ∧ inner ℝ γ' rootBeta = 0 := by
    have hab : inner ℝ γ' rootAlphaBeta = inner ℝ γ' rootAlpha + inner ℝ γ' rootBeta := by
      rw [← rootAlpha_add_rootBeta, inner_add_right]
    rcases rootSystemPhi_cases hγ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases rootSystemPhi_cases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [inner_neg_right, neg_eq_zero, hab] at hperp hzero') <;>
      first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd (neg_neg _).symm h2
      | exact ⟨by linarith, by linarith⟩
  have h01 : γ'.1.ofLp 0 = γ'.1.ofLp 1 := by
    have := inner_rootAlpha γ'; linarith [hαβ.1]
  have h12 : γ'.1.ofLp 1 = γ'.1.ofLp 2 := by
    have := inner_rootBeta γ'; linarith [hαβ.2]
  have hsum := E_sum_coords γ'
  refine hne (E_ext ?_ ?_ ?_) <;>
    simp only [ZeroMemClass.coe_zero, PiLp.zero_apply] <;> linarith

/-- Lemma `boundary` (`Shadows.tex:1192`): each side of the boundary of a `γ`-channel consists
of panels of a constant type `s_k`. -/
theorem channel_boundary {γ γ' : E} (hγ : γ ∈ rootSystemPhi) (hperp : inner ℝ γ' γ = 0)
    (hne : γ' ≠ 0) (w : W) :
    ∃ kIn kPos kNeg : ZMod 3, ∀ x ∈ gammaChannel γ w,
      inner ℝ (barycenter (x * s kIn) - barycenter x) γ' = 0 ∧
      0 < inner ℝ (barycenter (x * s kPos) - barycenter x) γ' ∧
      inner ℝ (barycenter (x * s kNeg) - barycenter x) γ' < 0 := by
  obtain ⟨n, m, hn, rfl⟩ := exists_coordEven w
  set j0 : ZMod 6 := ((m + 2 * n : ℤ) : ZMod 6)
  have hbas := stepDiffInt_basis j0
  obtain ⟨k0, hk0⟩ := hbas.2.2.2.1
  obtain ⟨k1, hk1⟩ := hbas.2.2.2.2.1
  obtain ⟨k2, hk2⟩ := hbas.2.2.2.2.2
  have hsum_step : (barycenter (coordEven n m * s 0) - barycenter (coordEven n m)) +
      (barycenter (coordEven n m * s 1) - barycenter (coordEven n m)) +
      (barycenter (coordEven n m * s 2) - barycenter (coordEven n m)) = 0 := by
    have h0 := six_smul_barycenter_mul_s_sub hn m 0
    have h1 := six_smul_barycenter_mul_s_sub hn m 1
    have h2 := six_smul_barycenter_mul_s_sub hn m 2
    simp only [Submodule.coe_sub, PiLp.sub_apply] at h0 h1 h2
    have hb0 : ((stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) 0).1 : ℝ) +
        (stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) 1).1 +
        (stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) 2).1 = 0 := by
      have h := hbas.1; dsimp only [j0] at h; exact_mod_cast h
    have hb1 : ((stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) 0).2.1 : ℝ) +
        (stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) 1).2.1 +
        (stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) 2).2.1 = 0 := by
      have h := hbas.2.1; dsimp only [j0] at h; exact_mod_cast h
    have hb2 : ((stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) 0).2.2 : ℝ) +
        (stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) 1).2.2 +
        (stepDiffInt ((m + 2 * n : ℤ) : ZMod 6) 2).2.2 = 0 := by
      have h := hbas.2.2.1; dsimp only [j0] at h; exact_mod_cast h
    apply E_ext <;> simp only [Submodule.coe_add, Submodule.coe_sub, PiLp.add_apply,
      PiLp.sub_apply, ZeroMemClass.coe_zero, PiLp.zero_apply] <;>
      linarith [h0.1, h1.1, h2.1, h0.2.1, h1.2.1, h2.2.1, h0.2.2, h1.2.2, h2.2.2, hb0, hb1, hb2]
  have hd0 : (3 : ℝ) • (barycenter (coordEven n m * s k0) - barycenter (coordEven n m)) =
      rootAlphaBeta ∨
      (3 : ℝ) • (barycenter (coordEven n m * s k0) - barycenter (coordEven n m)) =
        -rootAlphaBeta :=
    step_barycenter_eq_root hn m k0 rootAlphaBeta 1 0 (-1)
      (by simpa using rootAlphaBeta_coords) (by dsimp only [j0] at hk0; simpa using hk0)
  have hd1 : (3 : ℝ) • (barycenter (coordEven n m * s k1) - barycenter (coordEven n m)) =
      rootBeta ∨
      (3 : ℝ) • (barycenter (coordEven n m * s k1) - barycenter (coordEven n m)) = -rootBeta :=
    step_barycenter_eq_root hn m k1 rootBeta 0 1 (-1)
      (by simpa using rootBeta_coords) (by dsimp only [j0] at hk1; simpa using hk1)
  have hd2 : (3 : ℝ) • (barycenter (coordEven n m * s k2) - barycenter (coordEven n m)) =
      rootAlpha ∨
      (3 : ℝ) • (barycenter (coordEven n m * s k2) - barycenter (coordEven n m)) = -rootAlpha :=
    step_barycenter_eq_root hn m k2 rootAlpha 1 (-1) 0
      (by simpa using rootAlpha_coords) (by dsimp only [j0] at hk2; simpa using hk2)
  have hne_pair : ∀ (a b : ZMod 3) (ra rb : E),
      ((3 : ℝ) • (barycenter (coordEven n m * s a) - barycenter (coordEven n m)) = ra ∨
        (3 : ℝ) • (barycenter (coordEven n m * s a) - barycenter (coordEven n m)) = -ra) →
      ((3 : ℝ) • (barycenter (coordEven n m * s b) - barycenter (coordEven n m)) = rb ∨
        (3 : ℝ) • (barycenter (coordEven n m * s b) - barycenter (coordEven n m)) = -rb) →
      ra ≠ rb → ra ≠ -rb → a ≠ b := by
    rintro a b ra rb (ha | ha) (hb | hb) h1 h2 rfl
    · exact h1 (ha.symm.trans hb)
    · exact h2 (ha.symm.trans hb)
    · exact h2 (by rw [← neg_neg ra, ha.symm.trans hb])
    · exact h1 (neg_inj.mp (ha.symm.trans hb))
  have ha := rootAlpha_coords
  have hb := rootBeta_coords
  have hab := rootAlphaBeta_coords
  have hneq_ab_b : rootAlphaBeta ≠ rootBeta ∧ rootAlphaBeta ≠ -rootBeta :=
    ⟨fun h ↦ by have := congrArg (·.1.ofLp 0) h; linarith [hab.1, hb.1],
     fun h ↦ by
       have := congrArg (·.1.ofLp 0) h
       simp only [Submodule.coe_neg, PiLp.neg_apply] at this; linarith [hab.1, hb.1]⟩
  have hneq_ab_a : rootAlphaBeta ≠ rootAlpha ∧ rootAlphaBeta ≠ -rootAlpha :=
    ⟨fun h ↦ by have := congrArg (·.1.ofLp 1) h; linarith [hab.2.1, ha.2.1],
     fun h ↦ by
       have := congrArg (·.1.ofLp 1) h
       simp only [Submodule.coe_neg, PiLp.neg_apply] at this; linarith [hab.2.1, ha.2.1]⟩
  have hneq_b_a : rootBeta ≠ rootAlpha ∧ rootBeta ≠ -rootAlpha :=
    ⟨fun h ↦ by have := congrArg (·.1.ofLp 0) h; linarith [hb.1, ha.1],
     fun h ↦ by
       have := congrArg (·.1.ofLp 0) h
       simp only [Submodule.coe_neg, PiLp.neg_apply] at this; linarith [hb.1, ha.1]⟩
  have hk01 : k0 ≠ k1 := hne_pair k0 k1 rootAlphaBeta rootBeta hd0 hd1 hneq_ab_b.1 hneq_ab_b.2
  have hk02 : k0 ≠ k2 := hne_pair k0 k2 rootAlphaBeta rootAlpha hd0 hd2 hneq_ab_a.1 hneq_ab_a.2
  have hk12 : k1 ≠ k2 := hne_pair k1 k2 rootBeta rootAlpha hd1 hd2 hneq_b_a.1 hneq_b_a.2
  have hsum_k : ∀ {a b c : ZMod 3}, a ≠ b → a ≠ c → b ≠ c →
      (barycenter (coordEven n m * s a) - barycenter (coordEven n m)) +
      (barycenter (coordEven n m * s b) - barycenter (coordEven n m)) +
      (barycenter (coordEven n m * s c) - barycenter (coordEven n m)) = 0 := by
    intro a b c hab hac hbc
    rcases zmod3_cases_geom a with rfl | rfl | rfl <;>
      rcases zmod3_cases_geom b with rfl | rfl | rfl <;>
      rcases zmod3_cases_geom c with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc |
        convert hsum_step using 1
    all_goals abel
  have hfinish : ∀ (kIn ka kb : ZMod 3) (rIn ra : E),
      kIn ≠ ka → kIn ≠ kb → ka ≠ kb →
      rIn = γ ∨ rIn = -γ → ra ∈ rootSystemPhi → ra ≠ γ → ra ≠ -γ →
      ((3 : ℝ) • (barycenter (coordEven n m * s kIn) - barycenter (coordEven n m)) = rIn ∨
        (3 : ℝ) • (barycenter (coordEven n m * s kIn) - barycenter (coordEven n m)) = -rIn) →
      ((3 : ℝ) • (barycenter (coordEven n m * s ka) - barycenter (coordEven n m)) = ra ∨
        (3 : ℝ) • (barycenter (coordEven n m * s ka) - barycenter (coordEven n m)) = -ra) →
      ∃ kIn' kPos kNeg : ZMod 3, ∀ x ∈ gammaChannel γ (coordEven n m),
        inner ℝ (barycenter (x * s kIn') - barycenter x) γ' = 0 ∧
        0 < inner ℝ (barycenter (x * s kPos) - barycenter x) γ' ∧
        inner ℝ (barycenter (x * s kNeg) - barycenter x) γ' < 0 := by
    intro kIn ka kb rIn ra h1 h2 h3 hrIn hra hne1 hne2 hIn ha'
    have hin_zero : inner ℝ (barycenter (coordEven n m * s kIn) - barycenter (coordEven n m)) γ' =
        0 := by
      have hperp' : inner ℝ rIn γ' = 0 := by
        rcases hrIn with rfl | rfl <;>
          [rw [real_inner_comm, hperp]; rw [inner_neg_left, real_inner_comm, hperp, neg_zero]]
      have hs3 : (3 : ℝ) * inner ℝ (barycenter (coordEven n m * s kIn) - barycenter (coordEven n m))
          γ' = 0 := by
        rw [← real_inner_smul_left]
        rcases hIn with hIn | hIn
        · rw [hIn, hperp']
        · rw [hIn, inner_neg_left, hperp', neg_zero]
      linarith
    have ha_ne : inner ℝ (barycenter (coordEven n m * s ka) - barycenter (coordEven n m)) γ' ≠
        0 := by
      have hra_ne := inner_root_ne_zero_of_perp hγ hperp hne ra hra hne1 hne2
      intro h0
      have hs3 : (3 : ℝ) * inner ℝ (barycenter (coordEven n m * s ka) - barycenter (coordEven n m))
          γ' = 0 := by rw [h0, mul_zero]
      rw [← real_inner_smul_left] at hs3
      rcases ha' with ha' | ha' <;> rw [ha'] at hs3
      · exact hra_ne hs3
      · rw [inner_neg_left, neg_eq_zero] at hs3; exact hra_ne hs3
    have hsum_in : inner ℝ (barycenter (coordEven n m * s kIn) - barycenter (coordEven n m)) γ' +
        inner ℝ (barycenter (coordEven n m * s ka) - barycenter (coordEven n m)) γ' +
        inner ℝ (barycenter (coordEven n m * s kb) - barycenter (coordEven n m)) γ' = 0 := by
      rw [← inner_add_left, ← inner_add_left, hsum_k h1 h2 h3, inner_zero_left]
    have hinv : ∀ x ∈ gammaChannel γ (coordEven n m), ∀ k : ZMod 3,
        inner ℝ (barycenter (x * s k) - barycenter x) γ' =
          inner ℝ (barycenter (coordEven n m * s k) - barycenter (coordEven n m)) γ' := by
      intro x hx k
      rw [mem_gammaChannel_iff] at hx
      have hxk : x * s k = (x * (coordEven n m)⁻¹) * (coordEven n m * s k) := by
        simp [mul_assoc]
      have hx0 : x = (x * (coordEven n m)⁻¹) * coordEven n m := by simp [mul_assoc]
      have hbk : barycenter (x * s k) =
          (toAffineWeyl (x * (coordEven n m)⁻¹)).1 (barycenter (coordEven n m * s k)) := by
        rw [hxk, barycenter_mul]
      have hb0 : barycenter x =
          (toAffineWeyl (x * (coordEven n m)⁻¹)).1 (barycenter (coordEven n m)) := by
        conv_lhs => rw [hx0]
        rw [barycenter_mul]
      rw [inner_sub_left, inner_sub_left, hbk, hb0,
        inner_perp_invariant_of_mem_channelSubgroup hperp hx,
        inner_perp_invariant_of_mem_channelSubgroup hperp hx]
    rcases lt_or_gt_of_ne ha_ne with hlt | hgt
    · refine ⟨kIn, kb, ka, fun x hx ↦ ?_⟩
      rw [hinv x hx kIn, hinv x hx kb, hinv x hx ka]
      exact ⟨hin_zero, by linarith, hlt⟩
    · refine ⟨kIn, ka, kb, fun x hx ↦ ?_⟩
      rw [hinv x hx kIn, hinv x hx ka, hinv x hx kb]
      exact ⟨hin_zero, hgt, by linarith⟩
  have hPhi : rootAlpha ∈ rootSystemPhi ∧ rootBeta ∈ rootSystemPhi ∧
      rootAlphaBeta ∈ rootSystemPhi := by
    simp [mem_rootSystemPhi_iff]
  rcases rootSystemPhi_cases hγ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hfinish k2 k1 k0 rootAlpha rootBeta hk12.symm hk02.symm hk01.symm
      (Or.inl rfl) hPhi.2.1 hneq_b_a.1 hneq_b_a.2 hd2 hd1
  · exact hfinish k2 k1 k0 rootAlpha rootBeta hk12.symm hk02.symm hk01.symm
      (Or.inr (neg_neg rootAlpha).symm) hPhi.2.1 hneq_b_a.2
      (by simpa [neg_neg] using hneq_b_a.1) hd2 hd1
  · exact hfinish k1 k0 k2 rootBeta rootAlphaBeta hk01.symm hk12 hk02
      (Or.inl rfl) hPhi.2.2 hneq_ab_b.1 hneq_ab_b.2 hd1 hd0
  · exact hfinish k1 k0 k2 rootBeta rootAlphaBeta hk01.symm hk12 hk02
      (Or.inr (neg_neg rootBeta).symm) hPhi.2.2 hneq_ab_b.2
      (by simpa [neg_neg] using hneq_ab_b.1) hd1 hd0
  · exact hfinish k0 k1 k2 rootAlphaBeta rootBeta hk01 hk02 hk12
      (Or.inl rfl) hPhi.2.1 hneq_ab_b.1.symm
      (fun h ↦ hneq_ab_b.2 (by rw [h, neg_neg])) hd0 hd1
  · exact hfinish k0 k1 k2 rootAlphaBeta rootBeta hk01 hk02 hk12
      (Or.inr (neg_neg rootAlphaBeta).symm) hPhi.2.1
      (fun h ↦ hneq_ab_b.2 (by rw [h, neg_neg]))
      (by simpa [neg_neg] using hneq_ab_b.1.symm) hd0 hd1

private theorem inner_coroot_self_of_mem_rootSystemPhi {γ : E} (hγ : γ ∈ rootSystemPhi) :
    inner ℝ (coroot γ) γ = 2 := by
  have ha := rootAlpha_coords
  have hb := rootBeta_coords
  have hab := rootAlphaBeta_coords
  have hne : γ ≠ 0 := by
    rcases rootSystemPhi_cases hγ with rfl | rfl | rfl | rfl | rfl | rfl
    · intro h; have := congrArg (·.1.ofLp 0) h; simp at this; linarith [ha.1]
    · intro h; have := congrArg (·.1.ofLp 0) h; simp at this; linarith [ha.1]
    · intro h; have := congrArg (·.1.ofLp 1) h; simp at this; linarith [hb.2.1]
    · intro h; have := congrArg (·.1.ofLp 1) h; simp at this; linarith [hb.2.1]
    · intro h; have := congrArg (·.1.ofLp 0) h; simp at this; linarith [hab.1]
    · intro h; have := congrArg (·.1.ofLp 0) h; simp at this; linarith [hab.1]
  have hpos : inner ℝ γ γ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hne)
  rw [coroot_def, inner_smul_left, RCLike.conj_to_real]
  field_simp [hpos]

private theorem exists_mem_gammaTunnel {γ : E} (hγ : γ ∈ rootSystemPhi) (w : W) :
    ∃ t : ℤ, w ∈ gammaTunnel γ t := by
  obtain ⟨n, m, hn, rfl⟩ := exists_coordEven w
  rcases rootSystemPhi_cases hγ with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hk⟩ := hn.add (even_sub_epsParity m)
    exact ⟨k, (mem_gammaTunnel_alpha_coordEven_iff hn m k).mpr (by omega)⟩
  · obtain ⟨k, hk⟩ := hn.add (even_sub_epsParity m)
    refine ⟨-k - 1, ?_⟩
    rw [gammaTunnel_neg, show -(-k - 1) - 1 = k by ring]
    exact (mem_gammaTunnel_alpha_coordEven_iff hn m k).mpr (by omega)
  · obtain ⟨k, hk⟩ := even_add_epsParity m
    exact ⟨-k, (mem_gammaTunnel_beta_coordEven_iff hn m (-k)).mpr (by omega)⟩
  · obtain ⟨k, hk⟩ := even_add_epsParity m
    refine ⟨k - 1, ?_⟩
    rw [gammaTunnel_neg, show -(k - 1) - 1 = -k by ring]
    exact (mem_gammaTunnel_beta_coordEven_iff hn m (-k)).mpr (by omega)
  · obtain ⟨k, rfl⟩ := hn
    exact ⟨k, (mem_gammaTunnel_alphaBeta_coordEven_iff ⟨k, rfl⟩ m k).mpr (by ring)⟩
  · obtain ⟨k, rfl⟩ := hn
    refine ⟨-k - 1, ?_⟩
    rw [gammaTunnel_neg, show -(-k - 1) - 1 = k by ring]
    exact (mem_gammaTunnel_alphaBeta_coordEven_iff ⟨k, rfl⟩ m k).mpr (by ring)

/-- Proposition `once` (`Shadows.tex:1199`): every `γ`-tunnel and every `γ`-channel intersect
in a unique alcove. -/
theorem existsUnique_gammaTunnel_inter_gammaChannel {γ : E} (hγ : γ ∈ rootSystemPhi)
    (t : ℤ) (w₂ : W) : ∃! u : W, u ∈ gammaTunnel γ t ∧ u ∈ gammaChannel γ w₂ := by
  have hcor := inner_coroot_self_of_mem_rootSystemPhi hγ
  obtain ⟨k0, hk0⟩ := exists_mem_gammaTunnel hγ w₂
  rw [mem_gammaTunnel_iff] at hk0
  have hex : ∃ u : W, u ∈ gammaTunnel γ t ∧ u ∈ gammaChannel γ w₂ := by
    by_cases hev : Even (t - k0)
    · obtain ⟨c, hc⟩ := hev
      obtain ⟨g, hg, hgk⟩ := constVAdd_coroot_mem_toAffineWeyl_channelSubgroup hγ c
      refine ⟨g * w₂, ?_, ?_⟩
      · rw [mem_gammaTunnel_iff, barycenter_mul, hgk, AffineEquiv.constVAdd_apply, vadd_eq_add,
          inner_add_left, inner_smul_left, RCLike.conj_to_real, hcor]
        have ht : (t : ℝ) = (k0 : ℝ) + 2 * (c : ℝ) := by exact_mod_cast (by omega : t = k0 + 2 * c)
        exact ⟨by linarith, by linarith⟩
      · simpa [mem_gammaChannel_iff, mul_assoc] using hg
    · obtain ⟨d, hd⟩ := Int.not_even_iff_odd.mp hev
      obtain ⟨g, hg, hgk⟩ := affineRefl_mem_toAffineWeyl_channelSubgroup hγ (d + k0 + 1)
      refine ⟨g * w₂, ?_, ?_⟩
      · rw [mem_gammaTunnel_iff, barycenter_mul, hgk, affineRefl_apply, inner_sub_left,
          inner_smul_left, RCLike.conj_to_real, hcor]
        have ht : (t : ℝ) = 2 * ((d + k0 + 1 : ℤ) : ℝ) - (k0 : ℝ) - 1 := by
          exact_mod_cast (by omega : t = 2 * (d + k0 + 1) - k0 - 1)
        exact ⟨by linarith, by linarith⟩
      · simpa [mem_gammaChannel_iff, mul_assoc] using hg
  obtain ⟨u, hu1, hu2⟩ := hex
  refine ⟨u, ⟨hu1, hu2⟩, fun v ⟨hv1, hv2⟩ ↦ ?_⟩
  have hmem : v * u⁻¹ ∈ channelSubgroup γ := by
    rw [mem_gammaChannel_iff] at hu2 hv2
    simpa [mul_assoc] using (channelSubgroup γ).mul_mem hv2 ((channelSubgroup γ).inv_mem hu2)
  have hb : barycenter v = (toAffineWeyl (v * u⁻¹)).1 (barycenter u) := by
    rw [← barycenter_mul, inv_mul_cancel_right]
  rw [mem_gammaTunnel_iff] at hu1 hv1
  rcases mem_channelSubgroup_toAffineWeyl hmem with ⟨c, hc⟩ | ⟨c, hc⟩
  · rw [hb, hc, AffineEquiv.constVAdd_apply, vadd_eq_add, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, hcor] at hv1
    have hlt1 : (-1 : ℤ) < 2 * c := by exact_mod_cast (by linarith : (-1 : ℝ) < 2 * (c : ℝ))
    have hlt2 : 2 * c < (1 : ℤ) := by exact_mod_cast (by linarith : 2 * (c : ℝ) < 1)
    have hc0 : c = 0 := by omega
    subst hc0
    have h1 : toAffineWeyl (v * u⁻¹) = 1 := by
      apply Subtype.ext; rw [hc]; simp [AffineEquiv.constVAdd_zero]; rfl
    exact eq_of_mul_inv_eq_one (toAffineWeyl_injective (by simpa using h1))
  · rw [hb, hc, affineRefl_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, hcor] at hv1
    have hlt1 : 2 * t < 2 * c := by exact_mod_cast (by linarith : 2 * (t : ℝ) < 2 * (c : ℝ))
    have hlt2 : 2 * c < 2 * t + 2 := by
      exact_mod_cast (by linarith : 2 * (c : ℝ) < 2 * (t : ℝ) + 2)
    omega

/-- Tunnel-and-channel uniqueness expressed via `sameTunnel` and `sameChannel`. -/
theorem existsUnique_sameTunnel_and_sameChannel {γ : E} (hγ : γ ∈ rootSystemPhi)
    (w₁ w₂ : W) : ∃! u : W, sameTunnel γ u w₁ ∧ sameChannel γ u w₂ := by
  obtain ⟨t, ht⟩ := exists_mem_gammaTunnel hγ w₁
  obtain ⟨u, ⟨hu1, hu2⟩, huniq⟩ := existsUnique_gammaTunnel_inter_gammaChannel hγ t w₂
  refine ⟨u, ⟨(sameTunnel_def γ u w₁).mpr ⟨t, hu1, ht⟩, sameChannel_symm hu2⟩, ?_⟩
  rintro v ⟨hv, hvc⟩
  rw [sameTunnel_def] at hv
  obtain ⟨t', hv1, hv2⟩ := hv
  rw [mem_gammaTunnel_iff] at ht hv2
  have h1 : t < t' + 1 := by exact_mod_cast (ht.1.trans hv2.2 : (t : ℝ) < t' + 1)
  have h2 : t' < t + 1 := by exact_mod_cast (hv2.1.trans ht.2 : (t' : ℝ) < t + 1)
  have htt : t' = t := by omega
  exact huniq v ⟨htt ▸ hv1, sameChannel_symm hvc⟩

private theorem inner_perp_eq_of_sameChannel {γ γ' : E} (hperp : inner ℝ γ' γ = 0)
    {u v : W} (h : sameChannel γ u v) :
    inner ℝ (barycenter v) γ' = inner ℝ (barycenter u) γ' := by
  rw [sameChannel_def, mem_gammaChannel_iff] at h
  have hv : v = (v * u⁻¹) * u := by simp [mul_assoc]
  conv_lhs => rw [hv, barycenter_mul]
  exact inner_perp_invariant_of_mem_channelSubgroup hperp h (barycenter u)

private theorem inner_alphaBeta_perp_coordEven {n : ℤ} (hn : Even n) (m : ℤ) :
    6 * inner ℝ (barycenter (coordEven n m)) (rootAlpha - rootBeta) = 3 * ((n : ℝ) + 2 * m) := by
  have hi := inner_barycenter_coordEven hn m
  rw [inner_sub_right]
  linarith [hi.2.1, hi.2.2]

private theorem inner_beta_perp_coordEven {n : ℤ} (hn : Even n) (m : ℤ) :
    6 * inner ℝ (barycenter (coordEven n m)) ((2 : ℝ) • rootAlpha + rootBeta) =
      3 * (2 * (n : ℝ) + m - epsParity m) + 6 := by
  have hi := inner_barycenter_coordEven hn m
  rw [inner_add_right, inner_smul_right]
  linarith [hi.2.1, hi.2.2]

private theorem inner_alpha_perp_coordEven {n : ℤ} (hn : Even n) (m : ℤ) :
    6 * inner ℝ (barycenter (coordEven n m)) (rootAlpha + (2 : ℝ) • rootBeta) =
      3 * ((n : ℝ) - m - epsParity m) + 6 := by
  have hi := inner_barycenter_coordEven hn m
  rw [inner_add_right, inner_smul_right]
  linarith [hi.2.1, hi.2.2]

/-- Two even-coordinate alcoves lie in the same `(α + β)`-channel iff `n₁ - n₂ = 2(m₂ - m₁)`
(`Shadows.tex`, Corollary to Proposition `alphaplusbeta`). -/
theorem sameChannel_alphaBeta_coordEven_iff {n₁ n₂ : ℤ} (hn₁ : Even n₁) (hn₂ : Even n₂)
    (m₁ m₂ : ℤ) :
    sameChannel rootAlphaBeta (coordEven n₁ m₁) (coordEven n₂ m₂) ↔ n₁ - n₂ = 2 * (m₂ - m₁) := by
  have hperp : inner ℝ (rootAlpha - rootBeta) rootAlphaBeta = 0 := by
    rw [inner_sub_left, inner_rootAlphaBeta, inner_rootAlphaBeta]
    linarith [rootAlpha_coords.1, rootAlpha_coords.2.2, rootBeta_coords.1, rootBeta_coords.2.2]
  constructor
  · intro h
    have heq := inner_perp_eq_of_sameChannel hperp h
    have h1 := inner_alphaBeta_perp_coordEven hn₁ m₁
    have h2 := inner_alphaBeta_perp_coordEven hn₂ m₂
    have heqZ : n₁ + 2 * m₁ = n₂ + 2 * m₂ := by
      exact_mod_cast (by linarith : (n₁ : ℝ) + 2 * m₁ = n₂ + 2 * m₂)
    omega
  · intro h
    have hphi : rootAlphaBeta ∈ rootSystemPhi :=
      mem_rootSystemPhi_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    obtain ⟨u, ⟨htun, hchan⟩, _⟩ :=
      existsUnique_sameTunnel_and_sameChannel hphi (coordEven n₁ m₁) (coordEven n₂ m₂)
    obtain ⟨n', m', hn', rfl⟩ := exists_coordEven u
    rw [sameTunnel_alphaBeta_coordEven_iff hn' hn₁] at htun
    have heq := inner_perp_eq_of_sameChannel hperp hchan
    have h1 := inner_alphaBeta_perp_coordEven hn' m'
    have h2 := inner_alphaBeta_perp_coordEven hn₂ m₂
    have heqZ : n' + 2 * m' = n₂ + 2 * m₂ := by
      exact_mod_cast (by linarith : (n' : ℝ) + 2 * m' = n₂ + 2 * m₂)
    have hm : m' = m₁ := by omega
    rw [htun, hm] at hchan
    exact hchan

/-- `coordEven n m` lies in the same `(α + β)`-channel as `coordEven 0 k` iff `n + 2m = 2k`
(`Shadows.tex`, Proposition `alphaplusbeta`). -/
theorem sameChannel_alphaBeta_coordEven_zero_iff {n : ℤ} (hn : Even n) (m k : ℤ) :
    sameChannel rootAlphaBeta (coordEven n m) (coordEven 0 k) ↔ n + 2 * m = 2 * k := by
  rw [sameChannel_alphaBeta_coordEven_iff hn (by decide : Even (0 : ℤ)) m k]
  omega

/-- Two even-coordinate alcoves lie in the same `β`-channel iff
`2(n₁ - n₂) = (m₂ - ε_{m₂}) - (m₁ - ε_{m₁})` (`Shadows.tex`, Corollary to Prop. `beta`). -/
theorem sameChannel_beta_coordEven_iff {n₁ n₂ : ℤ} (hn₁ : Even n₁) (hn₂ : Even n₂)
    (m₁ m₂ : ℤ) :
    sameChannel rootBeta (coordEven n₁ m₁) (coordEven n₂ m₂) ↔
      2 * (n₁ - n₂) = (m₂ - epsParity m₂) - (m₁ - epsParity m₁) := by
  have hperp : inner ℝ ((2 : ℝ) • rootAlpha + rootBeta) rootBeta = 0 := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_rootBeta, inner_rootBeta]
    linarith [rootAlpha_coords.2.1, rootAlpha_coords.2.2, rootBeta_coords.2.1, rootBeta_coords.2.2]
  constructor
  · intro h
    have heq := inner_perp_eq_of_sameChannel hperp h
    have h1 := inner_beta_perp_coordEven hn₁ m₁
    have h2 := inner_beta_perp_coordEven hn₂ m₂
    have heqZ : 2 * n₁ + m₁ - epsParity m₁ = 2 * n₂ + m₂ - epsParity m₂ := by
      exact_mod_cast (by linarith :
        2 * (n₁ : ℝ) + m₁ - epsParity m₁ = 2 * n₂ + m₂ - epsParity m₂)
    omega
  · intro h
    have hphi : rootBeta ∈ rootSystemPhi :=
      mem_rootSystemPhi_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
    obtain ⟨u, ⟨htun, hchan⟩, _⟩ :=
      existsUnique_sameTunnel_and_sameChannel hphi (coordEven n₁ m₁) (coordEven n₂ m₂)
    obtain ⟨n', m', hn', rfl⟩ := exists_coordEven u
    rw [sameTunnel_beta_coordEven_iff hn' hn₁] at htun
    have heq := inner_perp_eq_of_sameChannel hperp hchan
    have h1 := inner_beta_perp_coordEven hn' m'
    have h2 := inner_beta_perp_coordEven hn₂ m₂
    have heqZ : 2 * n' + m' - epsParity m' = 2 * n₂ + m₂ - epsParity m₂ := by
      exact_mod_cast (by linarith :
        2 * (n' : ℝ) + m' - epsParity m' = 2 * n₂ + m₂ - epsParity m₂)
    obtain ⟨a', ha'⟩ := hn'
    obtain ⟨a₁, ha₁⟩ := hn₁
    rcases epsParity_zero_or_one m' with hm' | hm' <;>
      rcases epsParity_zero_or_one m₁ with hm₁ | hm₁
    · have hmn : m' = m₁ ∧ n' = n₁ := ⟨by omega, by omega⟩
      rw [hmn.1, hmn.2] at hchan
      exact hchan
    · exfalso; omega
    · exfalso; omega
    · have hmn : m' = m₁ ∧ n' = n₁ := ⟨by omega, by omega⟩
      rw [hmn.1, hmn.2] at hchan
      exact hchan

/-- `coordEven n m` lies in the same `β`-channel as `coordEven 0 (2k)` iff `2n + m - ε_m = 2k`
(`Shadows.tex`, Proposition `beta`). -/
theorem sameChannel_beta_coordEven_zero_iff {n : ℤ} (hn : Even n) (m k : ℤ) :
    sameChannel rootBeta (coordEven n m) (coordEven 0 (2 * k)) ↔
      2 * n + m - epsParity m = 2 * k := by
  rw [sameChannel_beta_coordEven_iff hn (by decide : Even (0 : ℤ)) m (2 * k), epsParity_two_mul]
  omega

/-- Two even-coordinate alcoves lie in the same `α`-channel iff
`n₁ - n₂ = (m₁ + ε_{m₁}) - (m₂ + ε_{m₂})` (`Shadows.tex`, Corollary to Prop. `alpha`). -/
theorem sameChannel_alpha_coordEven_iff {n₁ n₂ : ℤ} (hn₁ : Even n₁) (hn₂ : Even n₂)
    (m₁ m₂ : ℤ) :
    sameChannel rootAlpha (coordEven n₁ m₁) (coordEven n₂ m₂) ↔
      n₁ - n₂ = (m₁ + epsParity m₁) - (m₂ + epsParity m₂) := by
  have hperp : inner ℝ (rootAlpha + (2 : ℝ) • rootBeta) rootAlpha = 0 := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_rootAlpha, inner_rootAlpha]
    linarith [rootAlpha_coords.1, rootAlpha_coords.2.1, rootBeta_coords.1, rootBeta_coords.2.1]
  constructor
  · intro h
    have heq := inner_perp_eq_of_sameChannel hperp h
    have h1 := inner_alpha_perp_coordEven hn₁ m₁
    have h2 := inner_alpha_perp_coordEven hn₂ m₂
    have heqZ : n₁ - m₁ - epsParity m₁ = n₂ - m₂ - epsParity m₂ := by
      exact_mod_cast (by linarith :
        (n₁ : ℝ) - m₁ - epsParity m₁ = n₂ - m₂ - epsParity m₂)
    omega
  · intro h
    have hphi : rootAlpha ∈ rootSystemPhi := mem_rootSystemPhi_iff.mpr (Or.inl rfl)
    obtain ⟨u, ⟨htun, hchan⟩, _⟩ :=
      existsUnique_sameTunnel_and_sameChannel hphi (coordEven n₁ m₁) (coordEven n₂ m₂)
    obtain ⟨n', m', hn', rfl⟩ := exists_coordEven u
    rw [sameTunnel_alpha_coordEven_iff hn' hn₁] at htun
    have heq := inner_perp_eq_of_sameChannel hperp hchan
    have h1 := inner_alpha_perp_coordEven hn' m'
    have h2 := inner_alpha_perp_coordEven hn₂ m₂
    have heqZ : n' - m' - epsParity m' = n₂ - m₂ - epsParity m₂ := by
      exact_mod_cast (by linarith :
        (n' : ℝ) - m' - epsParity m' = n₂ - m₂ - epsParity m₂)
    have hm : m' = m₁ := by omega
    have hn_eq : n' = n₁ := by
      rw [hm] at htun
      omega
    rw [hm, hn_eq] at hchan
    exact hchan

/-- `coordEven n m` lies in the same `α`-channel as `coordEven 0 (2k)` iff `m - n + ε_m = 2k`
(`Shadows.tex`, Proposition `alpha`). -/
theorem sameChannel_alpha_coordEven_zero_iff {n : ℤ} (hn : Even n) (m k : ℤ) :
    sameChannel rootAlpha (coordEven n m) (coordEven 0 (2 * k)) ↔
      m - n + epsParity m = 2 * k := by
  rw [sameChannel_alpha_coordEven_iff hn (by decide : Even (0 : ℤ)) m (2 * k), epsParity_two_mul]
  omega

/-! ### Section 5.3 Lemma `symmetry`: `s₀`-symmetry of shadows in `regionS0` -/

/-- Every alcove `(n, m) ∈ regionS0` (with even `n`) has `s₀` as a left descent. -/
theorem isLeftDescent_zero_of_mem_regionS0 {n m : ℤ} (hn : Even n)
    (hmem : (n, m) ∈ regionS0) : cs.IsLeftDescent (coordEven n m) 0 := by
  rw [mem_regionS0_iff] at hmem
  dsimp only at hmem
  have hnf : ∃ ν μ : ℕ, 0 < ν ∧ coordEven n m = cs.wordProd (normalFormWord 0 ν μ) := by
    by_cases hm : 0 ≤ m
    · refine ⟨n.toNat, m.toNat, by omega, ?_⟩
      rw [coordEven_def, coordEvenWord_nonneg_nonneg (by omega) hm, normalFormWord_def, zero_add]
      congr 2
      have hna : (n.toNat : ZMod 3) = (n : ZMod 3) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [hna]
    · set ν := (n + m - epsParity m + 1).toNat
      set μ := (-m - 1).toNat
      have hep := epsParity_zero_or_one m
      have hν : 0 < ν := by
        by_cases hmeq : m = -n
        · have hm_ev : Even m := by rw [hmeq]; exact hn.neg
          have hm_ep : epsParity m = 0 := by simp [epsParity_def, hm_ev]
          omega
        · rcases hep with h | h <;> omega
      have hno : ¬Even ν := by
        intro h
        have h1 : Even (ν : ℤ) := by rwa [Int.even_natCast]
        have h2 : Even (n + m - epsParity m) := by
          rw [add_sub_assoc]; exact hn.add (even_sub_epsParity m)
        have h3 : Even (1 : ℤ) := by
          have heq : (1 : ℤ) = (ν : ℤ) - (n + m - epsParity m) := by dsimp [ν]; omega
          rw [heq]; exact h1.sub h2
        exact absurd h3 (by decide)
      have hw : wordsToCoords (normalFormWord 0 ν μ) = (n, m) := by
        rw [wordsToCoords_normalFormWord_zero hν, ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
          coordInv_def]
        have hep' : epsParity (μ : ℤ) = 1 - epsParity m := by
          have hμ : (μ : ℤ) = -m - 1 := by dsimp [μ]; omega
          rw [hμ]; linarith [epsParity_add_neg_sub_one m]
        rw [hep']
        apply Prod.ext <;> dsimp only [ν, μ] <;> omega
      refine ⟨ν, μ, hν, ?_⟩
      have hc := coordEven_wordsToCoords_normalFormWord 0 hν μ
      rw [hw] at hc
      dsimp only at hc
      exact hc
  obtain ⟨ν, μ, hν, hprod⟩ := hnf
  obtain ⟨ν', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hν.ne'
  have hred : cs.IsReduced (normalFormWord 0 (ν' + 1) μ) :=
    isReduced_normalFormWord 0 (ν' + 1) μ
  have hword : normalFormWord 0 (ν' + 1) μ =
      0 :: (gammaWord (0 + 1) ν' ++ deltaWord (0 + (ν' + 1 : ℕ) + 1) μ) := by
    rw [normalFormWord_def, gammaWord_succ, List.cons_append]
  have hlen : cs.length (coordEven n m) =
      (gammaWord (0 + 1) ν' ++ deltaWord (0 + (ν' + 1 : ℕ) + 1) μ).length + 1 := by
    rw [hprod, hred.eq, hword, List.length_cons]
  have hmul : cs.simple 0 * coordEven n m =
      cs.wordProd (gammaWord (0 + 1) ν' ++ deltaWord (0 + (ν' + 1 : ℕ) + 1) μ) := by
    rw [hprod, hword, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
  change cs.length (cs.simple 0 * coordEven n m) < cs.length (coordEven n m)
  rw [hmul, hlen]
  exact Nat.lt_succ_of_le (cs.length_wordProd_le _)

/-- Symmetry of the trivial shadow under left multiplication by `s₀` for alcoves in `regionS0`
(`Shadows.tex`, Lemma `symmetry`). -/
theorem s_zero_mul_mem_Sh_iff_of_regionS0 {n m : ℤ} (hn : Even n)
    (hmem : (n, m) ∈ regionS0) (x : W) :
    s 0 * x ∈ Sh (coordEven n m) ↔ x ∈ Sh (coordEven n m) :=
  s_mul_mem_Sh_iff (isLeftDescent_zero_of_mem_regionS0 hn hmem)

/-- Coordinate formula for left multiplication by `s₀`: `s₀ * (i, j) = (2 - i, j + i - 1)`. -/
theorem s_zero_mul_coordEven {i : ℤ} (hi : Even i) (j : ℤ) :
    s 0 * coordEven i j = coordEven (2 - i) (j + i - 1) := by
  apply barycenter_injective
  have hi' : Even (2 - i) := even_two.sub hi
  have hc0 := barycenter_coordEven_coords hi j
  have hc1 := barycenter_coordEven_coords hi' (j + i - 1)
  have hep : epsParity (j + i - 1) = 1 - epsParity j := by
    obtain ⟨u, rfl⟩ := hi
    rw [show j + (u + u) - 1 = (j - 1) + 2 * u by ring, epsParity_add_two_mul]
    by_cases hj : Even j <;> simp [epsParity_def, hj]
  have hepR : (epsParity (j + i - 1) : ℝ) = 1 - (epsParity j : ℝ) := by exact_mod_cast hep
  rw [barycenter_mul, toAffineWeyl_s0]
  have hrefl := affineRefl_rootAlphaBeta_coord 1 (barycenter (coordEven i j))
  apply E_ext <;> push_cast at hc1 hrefl ⊢ <;> linarith [hc0.1, hc0.2.1, hc0.2.2,
    hc1.1, hc1.2.1, hc1.2.2, hrefl.1, hrefl.2.1, hrefl.2.2, hepR]

/-- Left multiplication by `s₀` acts on barycenters as reflection across `H_{α+β, 1}`. -/
theorem barycenter_s_zero_mul (x : W) :
    barycenter (s 0 * x) = affineRefl rootAlphaBeta 1 (barycenter x) := by
  rw [barycenter_mul, toAffineWeyl_s0]

/-- Left multiplication by `s₀` acts on closed alcoves as reflection across `H_{α+β, 1}`. -/
theorem closedAlcove_s_zero_mul (x : W) :
    closedAlcove (s 0 * x) = (affineRefl rootAlphaBeta 1) '' closedAlcove x := by
  simp only [closedAlcove_def, map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, toAffineWeyl_s0,
    Set.image_image, Function.comp_apply]

end Papers.arxiv_2607_21054
