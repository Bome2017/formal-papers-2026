module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Wang, Nathan Lannan, "All parallel
   chip-firing games with $2|E|-|V|<|\sigma|<2|E|$ have period $2$", arXiv:2608.04153,
   https://arxiv.org/abs/2608.04153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ChipFiring.Parallel.Defs

/-!
# Prefix Heights, Waiting Rounds, and Edge Charges

This module formalizes the waiting-round selection and edge-charge machinery for parallel
chip-firing games on a finite connected simple graph `G : SimpleGraph V`:

1. **Prefix height** (`\eqref{eq:prefix}`): `prefixHeight G σ T q v t` measuring the signed
   firing discrepancy `T * u_v(t) - q * t`, its single-step difference, and periodicity modulo
   `T`.
2. **Waiting round selection** (`\label{lem:selection}`, `\eqref{eq:selected-waits}`,
   `\eqref{eq:selected-min}`): choosing a phase minimizing `prefixHeight` modulo `T` and stepping
   back by one round modulo `T` produces a round `waitingRound` on which `v` waits and attains a
   prefix-height bound within `q` of the global minimum.
3. **Edge charge** (`\eqref{eq:edge-charge}`, `\eqref{eq:K-as-h}`):
   the symmetric edge charge `edgeCharge` (and its `Sym2` quotient `sym2EdgeCharge`), its
   prefix-height identity, and nonpositivity whenever `2 * q < T` (equivalently activity
   `< 1 / 2`).
-/

public section

namespace Papers.arxiv_2608_04153

open SimpleGraph

/-! ### Prefix Height -/

section PrefixHeight

variable {V : Type*} [Fintype V]

/-- Prefix height `h_v(t) = T * u_v(t) - q * t` measuring how far vertex `v` is ahead of average
firing count `q / T` after `t` parallel chip-firing steps. -/
def prefixHeight (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (T q : ℕ) (v : V)
    (t : ℕ) : ℤ :=
  (T : ℤ) * (G.chipCumFire σ t v : ℤ) - (q : ℤ) * (t : ℤ)

/-- Unfolding equation for `prefixHeight`. -/
theorem prefixHeight_def (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (T q : ℕ) (v : V)
    (t : ℕ) :
    prefixHeight G σ T q v t = (T : ℤ) * (G.chipCumFire σ t v : ℤ) - (q : ℤ) * (t : ℤ) := by
  rfl

/-- At time `0`, every vertex has prefix height `0`. -/
@[simp, grind =]
theorem prefixHeight_zero (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (T q : ℕ)
    (v : V) : prefixHeight G σ T q v 0 = 0 := by
  simp [prefixHeight_def]

/-- Single-step change in prefix height: `h_v(t + 1) - h_v(t) = T * F_t(v) - q`. -/
theorem prefixHeight_succ_sub (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (T q : ℕ)
    (v : V) (t : ℕ) :
    prefixHeight G σ T q v (t + 1) - prefixHeight G σ T q v t =
      (T : ℤ) * (G.chipFireInd (G.chipStep^[t] σ) v : ℤ) - (q : ℤ) := by
  simp only [prefixHeight_def, G.chipCumFire_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- On a `T`-periodic configuration where vertex `v` fires `q` times per period, prefix height is
periodic with period `T`. -/
theorem prefixHeight_add_period {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ} {T q : ℕ}
    {v : V} (hper : G.chipStep^[T] σ = σ) (hcum : G.chipCumFire σ T v = q) (t : ℕ) :
    prefixHeight G σ T q v (t + T) = prefixHeight G σ T q v t := by
  have hfire : G.chipCumFire σ (t + T) v = q + G.chipCumFire σ t v := by
    rw [add_comm t T, G.chipCumFire_add, hper, hcum]
  rw [prefixHeight_def, prefixHeight_def, hfire, Nat.cast_add, Nat.cast_add]
  ring

/-- On a configuration where vertex `v` fires `q` times in `T` steps, `prefixHeight` vanishes at
time `T`. -/
theorem prefixHeight_period {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ} {T q : ℕ}
    {v : V} (hcum : G.chipCumFire σ T v = q) :
    prefixHeight G σ T q v T = 0 := by
  rw [prefixHeight_def, hcum]
  ring

private lemma prefixHeight_add_mul_period {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ}
    {T q : ℕ} {v : V} (hper : G.chipStep^[T] σ = σ) (hcum : G.chipCumFire σ T v = q)
    (r k : ℕ) : prefixHeight G σ T q v (r + k * T) = prefixHeight G σ T q v r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : r + (k + 1) * T = r + k * T + T := by ring
    rw [hk, prefixHeight_add_period hper hcum, ih]

/-- Reduction of `prefixHeight` modulo `T` on a `T`-periodic configuration where `v` fires `q`
times over one period. -/
theorem prefixHeight_mod_period {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ} {T q : ℕ}
    {v : V} (hper : G.chipStep^[T] σ = σ) (hcum : G.chipCumFire σ T v = q) (t : ℕ) :
    prefixHeight G σ T q v (t % T) = prefixHeight G σ T q v t := by
  have hdiv : t % T + t / T * T = t := by
    rw [mul_comm]
    exact Nat.mod_add_div t T
  conv_rhs => rw [← hdiv]
  exact (prefixHeight_add_mul_period hper hcum (t % T) (t / T)).symm

end PrefixHeight

/-! ### Waiting Round Selection -/

section WaitingRound

variable {V : Type*} [Fintype V]

/-- Given a `T`-periodic configuration `σ` (`T > 0`) where vertex `v` fires `q < T` times per
period, there exists a round `τ < T` at which `v` waits and `h_v(τ) - q ≤ h_v(t)` for all
`t : ℕ`. -/
theorem waitingRound_exists {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ} {T q : ℕ}
    {v : V} (hT : 0 < T) (hper : G.chipStep^[T] σ = σ) (hcum : G.chipCumFire σ T v = q)
    (hq : q < T) :
    ∃ τ < T, G.chipFireInd (G.chipStep^[τ] σ) v = 0 ∧
      ∀ t : ℕ, prefixHeight G σ T q v τ - (q : ℤ) ≤ prefixHeight G σ T q v t := by
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  obtain ⟨tStar, htStar_mem, htStar_min⟩ :=
    Finset.exists_min_image (Finset.range T) (fun t ↦ prefixHeight G σ T q v t) hne
  have htStar_lt : tStar < T := Finset.mem_range.mp htStar_mem
  have hmin_all : ∀ t : ℕ, prefixHeight G σ T q v tStar ≤ prefixHeight G σ T q v t := by
    intro t
    have hmem : t % T ∈ Finset.range T := Finset.mem_range.mpr (Nat.mod_lt t hT)
    simpa [prefixHeight_mod_period hper hcum t] using htStar_min (t % T) hmem
  let τ : ℕ := if tStar = 0 then T - 1 else tStar - 1
  have hτ_lt : τ < T := by
    dsimp only [τ]
    split_ifs <;> omega
  have hsucc : prefixHeight G σ T q v (τ + 1) = prefixHeight G σ T q v tStar := by
    dsimp only [τ]
    split_ifs with h0
    · have hadd : T - 1 + 1 = 0 + T := by omega
      rw [hadd, prefixHeight_add_period hper hcum, h0]
    · have hadd : tStar - 1 + 1 = tStar := by omega
      rw [hadd]
  have hstep_le : prefixHeight G σ T q v (τ + 1) ≤ prefixHeight G σ T q v τ := by
    rw [hsucc]
    exact hmin_all τ
  have hsub_le :
      (T : ℤ) * (G.chipFireInd (G.chipStep^[τ] σ) v : ℤ) - (q : ℤ) ≤ 0 := by
    rw [← prefixHeight_succ_sub]
    omega
  have hwait : G.chipFireInd (G.chipStep^[τ] σ) v = 0 := by
    rcases G.chipFireInd_eq_zero_or_one (G.chipStep^[τ] σ) v with h0 | h1
    · exact h0
    · rw [h1, Nat.cast_one, mul_one] at hsub_le
      omega
  refine ⟨τ, hτ_lt, hwait, fun t ↦ ?_⟩
  have hdrop : prefixHeight G σ T q v (τ + 1) = prefixHeight G σ T q v τ - (q : ℤ) := by
    have hdiff := prefixHeight_succ_sub G σ T q v τ
    rw [hwait, Nat.cast_zero, mul_zero, zero_sub] at hdiff
    linarith
  rw [← hdrop, hsucc]
  exact hmin_all t

/-- Chosen waiting round `τ_v < G.chipPeriod σ` for vertex `v` in a periodic configuration `σ`
with activity `< 1` on a connected graph `G`. -/
noncomputable def waitingRound {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {σ : V → ℕ} (hper : G.IsChipPeriodic σ) (ha : G.chipActivity σ < 1) (v : V) : ℕ :=
  Classical.choose
    (waitingRound_exists (G.chipPeriod_pos σ) ((G.isChipPeriodic_iff σ).mp hper)
      (hper.chipCumFire_chipPeriod_eq hG v) ((G.chipActivity_lt_one_iff σ).mp ha))

private lemma waitingRound_spec {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {σ : V → ℕ} (hper : G.IsChipPeriodic σ) (ha : G.chipActivity σ < 1) (v : V) :
    waitingRound hG hper ha v < G.chipPeriod σ ∧
      G.chipFireInd (G.chipStep^[waitingRound hG hper ha v] σ) v = 0 ∧
      ∀ t : ℕ,
        prefixHeight G σ (G.chipPeriod σ) (G.chipCommonFire σ) v (waitingRound hG hper ha v) -
            (G.chipCommonFire σ : ℤ) ≤
          prefixHeight G σ (G.chipPeriod σ) (G.chipCommonFire σ) v t :=
  Classical.choose_spec
    (waitingRound_exists (G.chipPeriod_pos σ) ((G.isChipPeriodic_iff σ).mp hper)
      (hper.chipCumFire_chipPeriod_eq hG v) ((G.chipActivity_lt_one_iff σ).mp ha))

/-- The selected waiting round `waitingRound hG hper ha v` lies strictly below
`G.chipPeriod σ`. -/
theorem waitingRound_lt {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {σ : V → ℕ}
    (hper : G.IsChipPeriodic σ) (ha : G.chipActivity σ < 1) (v : V) :
    waitingRound hG hper ha v < G.chipPeriod σ :=
  (waitingRound_spec hG hper ha v).1

/-- Vertex `v` does not fire at round `waitingRound hG hper ha v`. -/
theorem chipFireInd_waitingRound_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {σ : V → ℕ} (hper : G.IsChipPeriodic σ) (ha : G.chipActivity σ < 1)
    (v : V) :
    G.chipFireInd (G.chipStep^[waitingRound hG hper ha v] σ) v = 0 :=
  (waitingRound_spec hG hper ha v).2.1

/-- At round `waitingRound hG hper ha v`, vertex `v` holds strictly fewer than `G.degree v`
chips. -/
theorem chipStep_waitingRound_lt_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {σ : V → ℕ} (hper : G.IsChipPeriodic σ) (ha : G.chipActivity σ < 1)
    (v : V) :
    G.chipStep^[waitingRound hG hper ha v] σ v < G.degree v :=
  (G.chipFireInd_eq_zero_iff _ v).mp (chipFireInd_waitingRound_eq_zero hG hper ha v)

/-- Prefix-height minimality of `waitingRound hG hper ha v` up to a shift by
`G.chipCommonFire σ`. -/
theorem prefixHeight_waitingRound_sub_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {σ : V → ℕ} (hper : G.IsChipPeriodic σ) (ha : G.chipActivity σ < 1)
    (v : V) (t : ℕ) :
    prefixHeight G σ (G.chipPeriod σ) (G.chipCommonFire σ) v (waitingRound hG hper ha v) -
        (G.chipCommonFire σ : ℤ) ≤
      prefixHeight G σ (G.chipPeriod σ) (G.chipCommonFire σ) v t :=
  (waitingRound_spec hG hper ha v).2.2 t

end WaitingRound

/-! ### Edge Charge -/

section EdgeCharge

variable {V : Type*} [Fintype V]

/-- Edge charge `K_{vw} = (u_v(τ v) - u_w(τ v)) + (u_w(τ w) - u_v(τ w))` associated to a family
of rounds `τ : V → ℕ`. -/
def edgeCharge (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (τ : V → ℕ) (v w : V) :
    ℤ :=
  ((G.chipCumFire σ (τ v) v : ℤ) - (G.chipCumFire σ (τ v) w : ℤ)) +
    ((G.chipCumFire σ (τ w) w : ℤ) - (G.chipCumFire σ (τ w) v : ℤ))

/-- Unfolding equation for `edgeCharge`. -/
theorem edgeCharge_def (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (τ : V → ℕ)
    (v w : V) :
    edgeCharge G σ τ v w =
      ((G.chipCumFire σ (τ v) v : ℤ) - (G.chipCumFire σ (τ v) w : ℤ)) +
        ((G.chipCumFire σ (τ w) w : ℤ) - (G.chipCumFire σ (τ w) v : ℤ)) := by
  rfl

/-- Symmetry of `edgeCharge` in the endpoints `v` and `w`. -/
theorem edgeCharge_symm (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (τ : V → ℕ)
    (v w : V) :
    edgeCharge G σ τ v w = edgeCharge G σ τ w v := by
  rw [edgeCharge_def, edgeCharge_def, add_comm]

/-- On diagonal pairs `(v, v)`, `edgeCharge` vanishes. -/
@[simp]
theorem edgeCharge_self (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (τ : V → ℕ)
    (v : V) :
    edgeCharge G σ τ v v = 0 := by
  rw [edgeCharge_def]
  ring

/-- Edge charge lifted to unordered pairs `Sym2 V`. -/
def sym2EdgeCharge (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (τ : V → ℕ) :
    Sym2 V → ℤ :=
  Sym2.lift ⟨edgeCharge G σ τ, edgeCharge_symm G σ τ⟩

/-- Unfolding equation for `sym2EdgeCharge`. -/
theorem sym2EdgeCharge_def (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (τ : V → ℕ) :
    sym2EdgeCharge G σ τ = Sym2.lift ⟨edgeCharge G σ τ, edgeCharge_symm G σ τ⟩ := by
  rfl

/-- Evaluation of `sym2EdgeCharge` on an unordered pair `s(v, w)`. -/
@[simp]
theorem sym2EdgeCharge_mk (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (τ : V → ℕ)
    (v w : V) :
    sym2EdgeCharge G σ τ s(v, w) = edgeCharge G σ τ v w := by
  rw [sym2EdgeCharge_def, Sym2.lift_mk]

/-- Prefix-height identity `T * K_{vw} = (h_v(τ v) - h_v(τ w)) + (h_w(τ w) - h_w(τ v))`. -/
theorem mul_edgeCharge_eq_prefixHeight (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ)
    (τ : V → ℕ) (T q : ℕ) (v w : V) :
    (T : ℤ) * edgeCharge G σ τ v w =
      (prefixHeight G σ T q v (τ v) - prefixHeight G σ T q v (τ w)) +
        (prefixHeight G σ T q w (τ w) - prefixHeight G σ T q w (τ v)) := by
  rw [edgeCharge_def, prefixHeight_def, prefixHeight_def, prefixHeight_def, prefixHeight_def]
  ring

/-- Pointwise nonpositivity of `edgeCharge` under `2 * q < T` when `τ` satisfies the
prefix-height comparison at `(v, τ w)` and `(w, τ v)`. -/
theorem edgeCharge_nonpos_of_sub_le {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ}
    {τ : V → ℕ} {T q : ℕ} {v w : V} (hT : 0 < T) (hq : 2 * q < T)
    (hv : prefixHeight G σ T q v (τ v) - (q : ℤ) ≤ prefixHeight G σ T q v (τ w))
    (hw : prefixHeight G σ T q w (τ w) - (q : ℤ) ≤ prefixHeight G σ T q w (τ v)) :
    edgeCharge G σ τ v w ≤ 0 := by
  have hmul : (T : ℤ) * edgeCharge G σ τ v w ≤ 2 * (q : ℤ) := by
    rw [mul_edgeCharge_eq_prefixHeight G σ τ T q v w]
    linarith
  have hlt : (T : ℤ) * edgeCharge G σ τ v w < (T : ℤ) * 1 := by omega
  have hTpos : (0 : ℤ) < T := Nat.cast_pos.mpr hT
  have hlt1 : edgeCharge G σ τ v w < 1 := (mul_lt_mul_iff_right₀ hTpos).mp hlt
  omega

/-- If `0 < T`, `2 * q < T`, and `τ` satisfies `prefixHeight G σ T q u (τ u) - q ≤
prefixHeight G σ T q u t` at `u ∈ {v, w}`, then `edgeCharge G σ τ v w ≤ 0`. -/
theorem edgeCharge_nonpos_of_two_mul_lt {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ}
    {τ : V → ℕ} {T q : ℕ} {v w : V} (hT : 0 < T) (hq : 2 * q < T)
    (hv : ∀ t : ℕ, prefixHeight G σ T q v (τ v) - (q : ℤ) ≤ prefixHeight G σ T q v t)
    (hw : ∀ t : ℕ, prefixHeight G σ T q w (τ w) - (q : ℤ) ≤ prefixHeight G σ T q w t) :
    edgeCharge G σ τ v w ≤ 0 :=
  edgeCharge_nonpos_of_sub_le hT hq (hv (τ w)) (hw (τ v))

/-- Every pair `(v, w)` has nonpositive `edgeCharge` for `waitingRound` when
`2 * G.chipCommonFire σ < G.chipPeriod σ`. -/
theorem edgeCharge_waitingRound_nonpos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {σ : V → ℕ} (hper : G.IsChipPeriodic σ) (ha : G.chipActivity σ < 1)
    (h2 : 2 * G.chipCommonFire σ < G.chipPeriod σ) (v w : V) :
    edgeCharge G σ (waitingRound hG hper ha) v w ≤ 0 :=
  edgeCharge_nonpos_of_two_mul_lt (G.chipPeriod_pos σ) h2
    (prefixHeight_waitingRound_sub_le hG hper ha v)
    (prefixHeight_waitingRound_sub_le hG hper ha w)

/-- Every unordered pair `e : Sym2 V` has nonpositive `sym2EdgeCharge` for `waitingRound` when
`2 * G.chipCommonFire σ < G.chipPeriod σ`. -/
theorem sym2EdgeCharge_waitingRound_nonpos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {σ : V → ℕ} (hper : G.IsChipPeriodic σ) (ha : G.chipActivity σ < 1)
    (h2 : 2 * G.chipCommonFire σ < G.chipPeriod σ) (e : Sym2 V) :
    sym2EdgeCharge G σ (waitingRound hG hper ha) e ≤ 0 := by
  induction e using Sym2.ind with
  | _ v w =>
    rw [sym2EdgeCharge_mk]
    exact edgeCharge_waitingRound_nonpos hG hper ha h2 v w

/-- Every unordered pair `e : Sym2 V` has nonpositive `sym2EdgeCharge` for `waitingRound` when
`G.chipActivity σ < 1 / 2`. -/
theorem sym2EdgeCharge_waitingRound_nonpos_of_chipActivity_lt_half {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {σ : V → ℕ} (hper : G.IsChipPeriodic σ)
    (ha : G.chipActivity σ < 1 / 2) (e : Sym2 V) :
    sym2EdgeCharge G σ (waitingRound hG hper (lt_trans ha (by norm_num))) e ≤ 0 :=
  sym2EdgeCharge_waitingRound_nonpos hG hper (lt_trans ha (by norm_num))
    ((G.chipActivity_lt_half_iff σ).mp ha) e

end EdgeCharge

end Papers.arxiv_2608_04153
