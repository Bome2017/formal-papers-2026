module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Juan-Pablo Ortega,
   Florian Rossmannek, Bálint Daróczy, "Stability of input-output maps and their minimal
   realizations in state-linear, state-affine, LPV, and linear switched systems",
   arXiv:2607.03849, https://arxiv.org/abs/2607.03849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03849.SLSStability
public import Papers.arxiv_2607_03849.StateAffine

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stability, Uniform Forgetting, and Echo-State Limits for State-Affine Systems

Formalizes global uniform exponential stability (`SAS.IsGUESWith`, `SAS.IsGUES`), uniform
forgetting (`IsUF`) and uniform exponential forgetting (`IsUEFWith`, `IsUEF`) for state-output
response maps, their equivalences with `assocΨ`-decay and minimal GUES SAS realizations, the
infinite-horizon echo-state / fading-memory limits in both the `assocSLS.B` and `(b_u, d)` forms,
and a counterexample showing that the drift formula in `\label{rem:echo_fading}` (`L1471`) omits
the readout offset `S.d`.

## Main declarations

- `Papers.arxiv_2607_03849.SAS.IsGUESWith`, `Papers.arxiv_2607_03849.SAS.IsGUES`,
  `Papers.arxiv_2607_03849.SAS.IsGUESWith.state_sub_bound`: GUES and trajectory bounds.
- `Papers.arxiv_2607_03849.IsUF`, `Papers.arxiv_2607_03849.IsUEFWith`,
  `Papers.arxiv_2607_03849.IsUEF`: uniform forgetting and uniform exponential forgetting.
- `Papers.arxiv_2607_03849.isUEDWith_assocΨ_iff_isUEFWith`,
  `Papers.arxiv_2607_03849.exists_gues_sas_iff`,
  `Papers.arxiv_2607_03849.isUEF_of_isUF_finite_hankel`,
  `Papers.arxiv_2607_03849.minimal_sas_isGUESWith`: SAS stability equivalences.
- `Papers.arxiv_2607_03849.pastWord`, `Papers.arxiv_2607_03849.infiniteHorizonMap`,
  `Papers.arxiv_2607_03849.echo_limit_of_isGUESWith`,
  `Papers.arxiv_2607_03849.echo_limit_b_of_isGUESWith`: echo-state infinite-horizon limits.
- `Papers.arxiv_2607_03849.echo_fading_d_counterexample`: counterexample for omitted `+ d`.

## Source correspondence

Corresponds to Section 4.1 (`\label{def:hu}`, and `\label{rem:echo_fading}`) of `arXiv:2607.03849`.

## Formalization Notes

In `arXiv:2607.03849`, `\label{rem:echo_fading}` (`L1471`) states the infinite-horizon limit
without the constant readout offset `S.d`; `echo_limit_b_of_isGUESWith` establishes the corrected
limit `S.d + ∑' k, S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k))`, and
`echo_fading_d_counterexample` exhibits a minimal 1D GUES SAS where `d = 1` and `b = 0` so the
limit is `1 ≠ 0`.
-/

public section

namespace Papers.arxiv_2607_03849

noncomputable section

open scoped Matrix

/-! ### 1. GUES, Uniform Forgetting (UF), and UEF -/

section SASStability

variable {U : Type*} {n ny : ℕ}

/-- A SAS `S` is GUES with decay rate `β ∈ (0, 1)` if `S.assocSLS` is GUES with rate `β`. -/
def SAS.IsGUESWith (S : SAS U n ny) (β : ℝ) : Prop := S.assocSLS.IsGUESWith β

/-- Unfolded definition of `SAS.IsGUESWith`. -/
theorem SAS.isGUESWith_def (S : SAS U n ny) (β : ℝ) :
    S.IsGUESWith β ↔ S.assocSLS.IsGUESWith β := Iff.rfl

/-- A SAS is GUES if it is GUES with some decay rate `β ∈ (0, 1)`. -/
def SAS.IsGUES (S : SAS U n ny) : Prop := ∃ β : ℝ, S.IsGUESWith β

/-- Unfolded definition of `SAS.IsGUES`. -/
theorem SAS.isGUES_def (S : SAS U n ny) : S.IsGUES ↔ S.assocSLS.IsGUES := Iff.rfl

/-- Trajectory difference bound `‖x_Σ(x₀, w) - x_Σ(x₁, w)‖₂ ≤ C_g β^{|w|} ‖x₀ - x₁‖₂`. -/
theorem SAS.IsGUESWith.state_sub_bound {S : SAS U n ny} {β : ℝ} (h : S.IsGUESWith β) :
    ∃ Cg : ℝ, 1 ≤ Cg ∧ ∀ (w : List U) (x₀ x₁ : Fin n → ℝ),
      euclidNorm (S.toSSR.state x₀ w - S.toSSR.state x₁ w) ≤
        Cg * β ^ w.length * euclidNorm (x₀ - x₁) := by
  obtain ⟨_, _, _, Cg, hCg1, hAw⟩ := (SLS.isGUESWith_def S.assocSLS β).mp h
  refine ⟨Cg, hCg1, fun w x₀ x₁ ↦ ?_⟩
  rw [S.toSSR_state_sub x₀ x₁ w]
  have hAw' : l2Norm (wordProd S.A w) ≤ Cg * β ^ w.length := by
    simpa [SAS.assocSLS_A_eq] using hAw w
  exact (l2Norm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hAw' (euclidNorm_nonneg _))

/-- Uniform forgetting (UF) of an SO response map `H : U* → ℝ^{n_y}`. -/
def IsUF (H : List U → Fin ny → ℝ) : Prop :=
  (∃ S : ℝ, 0 ≤ S ∧ ∀ (u : U) (v : List U), euclidNorm (H (u :: v) - H v) ≤ S) ∧
    ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, 1 ≤ T ∧ ∀ t ≥ T, ∀ (v : List U), v.length = t → ∀ w : List U,
      euclidNorm (H (w ++ v) - H v) ≤ ε

/-- Unfolded definition of `IsUF`. -/
theorem isUF_def (H : List U → Fin ny → ℝ) :
    IsUF H ↔ (∃ S : ℝ, 0 ≤ S ∧ ∀ (u : U) (v : List U), euclidNorm (H (u :: v) - H v) ≤ S) ∧
      ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, 1 ≤ T ∧ ∀ t ≥ T, ∀ (v : List U), v.length = t → ∀ w : List U,
        euclidNorm (H (w ++ v) - H v) ≤ ε := Iff.rfl

private lemma euclidNorm_append_sub_le_length_mul {H : List U → Fin ny → ℝ} {S : ℝ}
    (hstep : ∀ (u : U) (v : List U), euclidNorm (H (u :: v) - H v) ≤ S) (w v : List U) :
    euclidNorm (H (w ++ v) - H v) ≤ (w.length : ℝ) * S := by
  induction w with
  | nil => simp
  | cons u w ih =>
    have hdecomp : H ((u :: w) ++ v) - H v =
        (H (u :: (w ++ v)) - H (w ++ v)) + (H (w ++ v) - H v) := by
      simp only [List.cons_append]; abel
    rw [hdecomp, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    have hadd := euclidNorm_add_le (H (u :: (w ++ v)) - H (w ++ v)) (H (w ++ v) - H v)
    linarith [hadd, hstep u (w ++ v)]

/-- Any UF response map has uniformly bounded prefix differences `‖H (w ++ v) - H v‖₂`. -/
theorem IsUF.bddAbove_append_sub {H : List U → Fin ny → ℝ} (huf : IsUF H) :
    BddAbove {r | ∃ w v : List U, r = euclidNorm (H (w ++ v) - H v)} := by
  obtain ⟨⟨S, hS0, hstep⟩, hlim⟩ := huf; obtain ⟨T, _, hT⟩ := hlim 1 one_pos
  refine ⟨1 + (T : ℝ) * S, ?_⟩; rintro _ ⟨w, v, rfl⟩
  by_cases hw : w.length ≤ T
  · have h2 : (w.length : ℝ) * S ≤ (T : ℝ) * S :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hS0
    linarith [euclidNorm_append_sub_le_length_mul hstep w v]
  · have hw_gt : T < w.length := Nat.lt_of_not_le hw
    let k := w.length - T; let w₁ := w.take k; let w₂ := w.drop k
    have hw₂_len : w₂.length = T := by dsimp [w₂, k]; rw [List.length_drop]; omega
    have htail := hT (T + v.length) (by omega) (w₂ ++ v) (by rw [List.length_append, hw₂_len]) w₁
    have hhead : euclidNorm (H (w₂ ++ v) - H v) ≤ (T : ℝ) * S := by
      simpa [hw₂_len] using euclidNorm_append_sub_le_length_mul hstep w₂ v
    have heq : H (w ++ v) - H v =
        (H (w₁ ++ (w₂ ++ v)) - H (w₂ ++ v)) + (H (w₂ ++ v) - H v) := by
      rw [← List.append_assoc, List.take_append_drop k w]; abel
    rw [heq]; exact (euclidNorm_add_le _ _).trans (add_le_add htail hhead)

/-- Equivalence between `IsUF` and the `sup`/`lim` formulation for nonempty `U`. -/
theorem isUF_iff_tendsto_sSup [Nonempty U] (H : List U → Fin ny → ℝ) :
    IsUF H ↔ BddAbove {r | ∃ (u : U) (v : List U), r = euclidNorm (H (u :: v) - H v)} ∧
      (∀ t ≥ 1, BddAbove {r | ∃ (v w : List U), v ≠ [] ∧ v.length = t ∧
        r = euclidNorm (H (w ++ v) - H v)}) ∧
      Filter.Tendsto (fun t ↦ sSup {r | ∃ (v w : List U), v ≠ [] ∧ v.length = t ∧
        r = euclidNorm (H (w ++ v) - H v)}) Filter.atTop (nhds 0) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let St : ℕ → Set ℝ :=
    fun t ↦ {r | ∃ (v w : List U), v ≠ [] ∧ v.length = t ∧ r = euclidNorm (H (w ++ v) - H v)}
  have hne_t : ∀ t ≥ 1, (St t).Nonempty := fun t ht ↦ by
    have hvne : List.replicate t u₀ ≠ [] := fun h ↦ by
      have := congrArg List.length h; simp at this; omega
    exact ⟨_, List.replicate t u₀, [], hvne, List.length_replicate, rfl⟩
  have hbdd_iff : BddAbove {r | ∃ (u : U) (v : List U), r = euclidNorm (H (u :: v) - H v)} ↔
      ∃ S : ℝ, 0 ≤ S ∧ ∀ (u : U) (v : List U), euclidNorm (H (u :: v) - H v) ≤ S :=
    ⟨fun ⟨S, hS⟩ ↦ ⟨max 0 S, le_max_left _ _, fun u v ↦ (hS ⟨u, v, rfl⟩).trans (le_max_right _ _)⟩,
     fun ⟨S, _, hS⟩ ↦ ⟨S, by rintro _ ⟨u, v, rfl⟩; exact hS u v⟩⟩
  constructor
  · intro huf
    have hbdd_t : ∀ t ≥ 1, BddAbove (St t) := fun t _ ↦
      let ⟨B, hB⟩ := huf.bddAbove_append_sub; ⟨B, fun _ ⟨v, w, _, _, hr⟩ ↦ hB ⟨w, v, hr⟩⟩
    refine ⟨hbdd_iff.mpr huf.1, hbdd_t, ?_⟩; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T, hT1, hT⟩ := huf.2 (ε / 2) (half_pos hε); refine ⟨T, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := hT1.trans ht
    have hsup_nonneg : 0 ≤ sSup (St t) := by
      rcases hne_t t ht1 with ⟨_, v, w, hvne, hv, rfl⟩
      exact (euclidNorm_nonneg _).trans (le_csSup (hbdd_t t ht1) ⟨v, w, hvne, hv, rfl⟩)
    have hsup_le := csSup_le (hne_t t ht1) fun _ ⟨v, _, _, hv, hr⟩ ↦ hr ▸ hT t ht v hv _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]; linarith
  · rintro ⟨hbdd, hbdd_t, hlim⟩; refine ⟨hbdd_iff.mp hbdd, fun ε hε ↦ ?_⟩
    rw [Metric.tendsto_atTop] at hlim; obtain ⟨T₀, hT₀⟩ := hlim ε hε
    refine ⟨max T₀ 1, le_max_right _ _, fun t ht v hv w ↦ ?_⟩
    have hvne : v ≠ [] := fun heq ↦ by rw [heq, List.length_nil] at hv; omega
    have h1 := hT₀ t ((le_max_left T₀ 1).trans ht); rw [Real.dist_eq, sub_zero] at h1
    exact (le_csSup (hbdd_t t ((le_max_right T₀ 1).trans ht)) ⟨v, w, hvne, hv, rfl⟩).trans
      ((le_abs_self _).trans_lt h1).le

/-- Uniform exponential forgetting (UEF) with rate `β ∈ (0, 1)`. -/
def IsUEFWith (H : List U → Fin ny → ℝ) (β : ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ ∃ Cf : ℝ, 0 < Cf ∧
    ∀ (v w : List U), euclidNorm (H (w ++ v) - H v) ≤ Cf * β ^ v.length

/-- Unfolded definition of `IsUEFWith`. -/
theorem isUEFWith_def (H : List U → Fin ny → ℝ) (β : ℝ) :
    IsUEFWith H β ↔ 0 < β ∧ β < 1 ∧ ∃ Cf : ℝ, 0 < Cf ∧
      ∀ (v w : List U), euclidNorm (H (w ++ v) - H v) ≤ Cf * β ^ v.length := Iff.rfl

/-- Uniform exponential forgetting (UEF) with some rate `β ∈ (0, 1)`. -/
def IsUEF (H : List U → Fin ny → ℝ) : Prop := ∃ β : ℝ, IsUEFWith H β

/-- Unfolded definition of `IsUEF`. -/
theorem isUEF_def (H : List U → Fin ny → ℝ) : IsUEF H ↔ ∃ β : ℝ, IsUEFWith H β := Iff.rfl

/-- UEF implies UF. -/
theorem IsUEFWith.isUF {H : List U → Fin ny → ℝ} {β : ℝ} (h : IsUEFWith H β) : IsUF H := by
  obtain ⟨hβ0, hβ1, Cf, hCf, hbd⟩ := h
  refine ⟨⟨Cf, hCf.le, fun u v ↦
    (hbd v [u]).trans (mul_le_of_le_one_right hCf.le (pow_le_one₀ hβ0.le hβ1.le))⟩, fun ε hε ↦ ?_⟩
  have htend : Filter.Tendsto (fun t : ℕ ↦ Cf * β ^ t) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul Cf
  rw [Metric.tendsto_atTop] at htend; obtain ⟨T₀, hT₀⟩ := htend ε hε
  refine ⟨max T₀ 1, le_max_right _ _, fun t ht v hv w ↦ ?_⟩
  have h1 := hT₀ t ((le_max_left T₀ 1).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCf.le (pow_nonneg hβ0.le t))] at h1
  rw [← hv] at h1; exact (hbd v w).trans h1.le

/-- `IsUEF` implies `IsUF`. -/
theorem IsUEF.isUF {H : List U → Fin ny → ℝ} (h : IsUEF H) : IsUF H := let ⟨_, hβ⟩ := h; hβ.isUF

private lemma euclidNorm_append_sub_geom_bound {H : List U → Fin ny → ℝ} {β Ced : ℝ}
    (hbd : ∀ (u : U) (v : List U), euclidNorm (assocΨ H u v) ≤ Ced * β ^ v.length)
    (w v : List U) :
    euclidNorm (H (w ++ v) - H v) ≤ Ced * β ^ v.length * ∑ k ∈ Finset.range w.length, β ^ k := by
  induction w with
  | nil => simp
  | cons u w ih =>
    have hdecomp : H ((u :: w) ++ v) - H v = assocΨ H u (w ++ v) + (H (w ++ v) - H v) := by
      simp only [List.cons_append, assocΨ_apply]; abel
    rw [hdecomp, List.length_cons, Finset.sum_range_succ, mul_add]
    have hhead : euclidNorm (assocΨ H u (w ++ v)) ≤ Ced * β ^ v.length * β ^ w.length := by
      have h1 := hbd u (w ++ v); rw [List.length_append, add_comm, pow_add] at h1
      simpa [mul_assoc] using h1
    linarith [euclidNorm_add_le (assocΨ H u (w ++ v)) (H (w ++ v) - H v)]

/-- `assocΨ H` is UED with rate `β` iff `H` is UEF with rate `β`. -/
theorem isUEDWith_assocΨ_iff_isUEFWith (H : List U → Fin ny → ℝ) (β : ℝ) :
    IsUEDWith (assocΨ H) β ↔ IsUEFWith H β := by
  rw [isUEDWith_def, isUEFWith_def]; constructor
  · rintro ⟨hβ0, hβ1, Ced, _, hbd⟩; have h1β : 0 < 1 - β := sub_pos.mpr hβ1
    refine ⟨hβ0, hβ1, Ced / (1 - β), div_pos (by linarith) h1β, fun v w ↦ ?_⟩
    have hsum_le : ∑ k ∈ Finset.range w.length, β ^ k ≤ 1 / (1 - β) := by
      have hle : (∑ k ∈ Finset.range w.length, β ^ k) * (1 - β) ≤ 1 := by
        rw [geom_sum_mul_neg]; linarith [pow_nonneg hβ0.le w.length]
      exact (le_div_iff₀ h1β).mpr (by simpa [one_mul] using hle)
    have h1 := euclidNorm_append_sub_geom_bound hbd w v
    have h2 := mul_le_mul_of_nonneg_left hsum_le
      (mul_nonneg (by linarith : 0 ≤ Ced) (pow_nonneg hβ0.le v.length))
    exact h1.trans (h2.trans_eq (by ring))
  · rintro ⟨hβ0, hβ1, Cf, _, hbd⟩
    exact ⟨hβ0, hβ1, max 1 Cf, le_max_left _ _, fun u v ↦ by
      rw [assocΨ_apply]
      exact (hbd v [u]).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hβ0.le _))⟩

/-- If `H` is UF, then `assocΨ H` is UD. -/
theorem isUD_assocΨ_of_isUF {H : List U → Fin ny → ℝ} (huf : IsUF H) : IsUD (assocΨ H) := by
  refine ⟨⟨huf.1.choose, huf.1.choose_spec.1, fun u v ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · rw [assocΨ_apply]; exact huf.1.choose_spec.2 u v
  · obtain ⟨T, _, hT⟩ := huf.2 ε hε
    exact ⟨T, fun t ht v hv u ↦ by rw [assocΨ_apply]; exact hT t ht v hv [u]⟩

/-- `H` admits a GUES SAS realization iff `H` is UF and `hankelSpace (assocΨ H)` is
finite-dimensional (for nonempty `U`). -/
theorem exists_gues_sas_iff [Nonempty U] (H : List U → Fin ny → ℝ) :
    (∃ (n : ℕ) (S : SAS U n ny), S.Realizes H ∧ S.IsGUES) ↔
      IsUF H ∧ Module.Finite ℝ (hankelSpace (assocΨ H)) := by
  constructor
  · rintro ⟨n, S, hreal, β, hgues⟩
    have hreal_sls := ((S.realizes_iff_assocSLS H).mp hreal).1
    have huef := (isUEDWith_assocΨ_iff_isUEFWith H β).mp
      (sls_guesWith_implies_isUEDWith S.assocSLS (assocΨ H) hreal_sls hgues)
    exact ⟨huef.isUF, (realizes_sls_iff_finite_hankelSpace (assocΨ H)).mp
      ⟨n, S.assocSLS, hreal_sls⟩⟩
  · rintro ⟨huf, hfin⟩
    obtain ⟨n, R, hR_real, β, hR_gues⟩ :=
      (exists_gues_sls_iff (assocΨ H)).mpr ⟨isUD_assocΨ_of_isUF huf, hfin⟩
    exact ⟨n, sasOfSLS H R, (sasOfSLS_realizes H R).mpr hR_real, β,
      by simpa [SAS.isGUESWith_def, assocSLS_sasOfSLS] using hR_gues⟩

/-- If `H` is UF and `hankelSpace (assocΨ H)` is finite-dimensional, then `H` is UEF
(for nonempty `U`). -/
theorem isUEF_of_isUF_finite_hankel [Nonempty U] (H : List U → Fin ny → ℝ)
    (hfin : Module.Finite ℝ (hankelSpace (assocΨ H))) (huf : IsUF H) : IsUEF H := by
  obtain ⟨β, hued⟩ := isUED_of_finite_hankel_isUD (assocΨ H) hfin (isUD_assocΨ_of_isUF huf)
  exact ⟨β, (isUEDWith_assocΨ_iff_isUEFWith H β).mp hued⟩

/-- If `H` is UEF with rate `β`, every minimal SAS realization of `H` is GUES with rate `β`
(for nonempty `U`). -/
theorem minimal_sas_isGUESWith [Nonempty U] (H : List U → Fin ny → ℝ)
    {β : ℝ} (huef : IsUEFWith H β) {n : ℕ} (S : SAS U n ny) (hmin : S.IsMinimal H) :
    S.IsGUESWith β :=
  minimal_sls_isGUESWith (assocΨ H) ((isUEDWith_assocΨ_iff_isUEFWith H β).mpr huef)
    S.assocSLS hmin.assocSLS

/-! ### 2. Infinite-Horizon Echo-State / Fading-Memory Limits -/

/-- Suffix word `u_{k-1} ⋯ u_0` formed from the first `k` entries of `u_seq : ℕ → U`. -/
def pastWord (u_seq : ℕ → U) (k : ℕ) : List U :=
  List.reverse (List.ofFn (fun i : Fin k ↦ u_seq i.1))

@[simp, grind =] theorem pastWord_zero (u_seq : ℕ → U) : pastWord u_seq 0 = [] := by rfl
@[simp, grind =] theorem pastWord_succ (u_seq : ℕ → U) (k : ℕ) :
    pastWord u_seq (k + 1) = u_seq k :: pastWord u_seq k := by
  rw [pastWord, List.ofFn_succ', List.concat_eq_append, List.reverse_append]; simp [pastWord]
@[simp, grind =] theorem pastWord_length (u_seq : ℕ → U) (k : ℕ) :
    (pastWord u_seq k).length = k := by simp [pastWord]

/-- Infinite-horizon response map `H [] + ∑' k, assocΨ H (u_seq k) (pastWord u_seq k)`. -/
def infiniteHorizonMap (H : List U → Fin ny → ℝ) (u_seq : ℕ → U) : Fin ny → ℝ :=
  H [] + ∑' k : ℕ, assocΨ H (u_seq k) (pastWord u_seq k)

/-- Unfolded definition of `infiniteHorizonMap`. -/
theorem infiniteHorizonMap_def (H : List U → Fin ny → ℝ) (u_seq : ℕ → U) :
    infiniteHorizonMap H u_seq = H [] + ∑' k : ℕ, assocΨ H (u_seq k) (pastWord u_seq k) := by rfl

private lemma sub_pastWord_eq_sum (H : List U → Fin ny → ℝ) (u_seq : ℕ → U) (m : ℕ) :
    H (pastWord u_seq m) - H [] =
      ∑ k ∈ Finset.range m, assocΨ H (u_seq k) (pastWord u_seq k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih, pastWord_succ, assocΨ_apply]; abel

/-- Under `IsUEFWith H β`, the differenced increments are summable and finite-horizon outputs
converge to `infiniteHorizonMap H u_seq`. -/
theorem tendsto_infiniteHorizonMap_of_isUEFWith {H : List U → Fin ny → ℝ} {β : ℝ}
    (huef : IsUEFWith H β) (u_seq : ℕ → U) :
    Summable (fun k : ℕ ↦ assocΨ H (u_seq k) (pastWord u_seq k)) ∧
      Filter.Tendsto (fun t : ℕ ↦ H (pastWord u_seq (t + 1)))
        Filter.atTop (nhds (infiniteHorizonMap H u_seq)) := by
  obtain ⟨hβ0, hβ1, Cf, _, hbd⟩ := huef
  have hsum : Summable (fun k : ℕ ↦ assocΨ H (u_seq k) (pastWord u_seq k)) :=
    ((summable_geometric_of_lt_one hβ0.le hβ1).mul_left Cf).of_norm_bounded fun k ↦ by
      rw [assocΨ_apply]
      exact (norm_le_euclidNorm _).trans
        ((hbd (pastWord u_seq k) [u_seq k]).trans_eq (by rw [pastWord_length]))
  have heq : (fun t : ℕ ↦ H (pastWord u_seq (t + 1))) =
      fun t : ℕ ↦ H [] + ∑ k ∈ Finset.range (t + 1), assocΨ H (u_seq k) (pastWord u_seq k) := by
    ext t i; have ht := congrFun (sub_pastWord_eq_sum H u_seq (t + 1)) i
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply] at ht ⊢; linarith
  rw [heq, infiniteHorizonMap]
  exact ⟨hsum, tendsto_const_nhds.add
    (hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))⟩

/-- Echo-state / fading-memory infinite-horizon limit for a GUES SAS `S` realizing `H`. -/
theorem echo_limit_of_isGUESWith {S : SAS U n ny} {H : List U → Fin ny → ℝ} {β : ℝ}
    (hreal : S.Realizes H) (hgues : S.IsGUESWith β) (u_seq : ℕ → U) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ,
      euclidNorm (S.C *ᵥ (wordProd S.A (List.reverse (List.ofFn (fun i : Fin k ↦ u_seq i.1))) *ᵥ
        S.assocSLS.B (u_seq k))) ≤ K * β ^ k) ∧
    Summable (fun k : ℕ ↦
      S.C *ᵥ (wordProd S.A (List.reverse (List.ofFn (fun i : Fin k ↦ u_seq i.1))) *ᵥ
        S.assocSLS.B (u_seq k))) ∧
    Filter.Tendsto
      (fun t : ℕ ↦ H (List.reverse (List.ofFn (fun i : Fin (t + 1) ↦ u_seq i.1))))
      Filter.atTop (nhds (H [] + ∑' k : ℕ,
        S.C *ᵥ (wordProd S.A (List.reverse (List.ofFn (fun i : Fin k ↦ u_seq i.1))) *ᵥ
          S.assocSLS.B (u_seq k)))) := by
  have hreal_sls := ((S.realizes_iff_assocSLS H).mp hreal).1
  have huef := (isUEDWith_assocΨ_iff_isUEFWith H β).mp
    (sls_guesWith_implies_isUEDWith S.assocSLS (assocΨ H) hreal_sls hgues)
  obtain ⟨hβ0, _, ⟨M, hM0, hB⟩, Cg, _, hAw⟩ := (SLS.isGUESWith_def S.assocSLS β).mp hgues
  have hterm_eq : ∀ k : ℕ, S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.assocSLS.B (u_seq k)) =
      assocΨ H (u_seq k) (pastWord u_seq k) := fun k ↦ by
    simpa [SAS.assocSLS_C, SAS.assocSLS_A_eq] using
      ((SLS.realizes_def S.assocSLS (assocΨ H)).mp hreal_sls (u_seq k) (pastWord u_seq k)).symm
  have hnorm_bd : ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ,
      euclidNorm (S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.assocSLS.B (u_seq k))) ≤
        K * β ^ k := by
    refine ⟨l2Norm S.C * Cg * M, mul_nonneg (mul_nonneg (l2Norm_nonneg _) (by linarith)) hM0,
      fun k ↦ ?_⟩
    have hAwk : l2Norm (wordProd S.A (pastWord u_seq k)) ≤ Cg * β ^ k := by
      simpa [SAS.assocSLS_A_eq, pastWord_length] using hAw (pastWord u_seq k)
    refine (((l2Norm_mulVec S.C _).trans (mul_le_mul_of_nonneg_left
      ((l2Norm_mulVec _ _).trans (mul_le_mul hAwk (hB _) (euclidNorm_nonneg _)
        (mul_nonneg (by linarith) (pow_nonneg hβ0.le _)))) (l2Norm_nonneg _)))).trans_eq
      (by ring)
  obtain ⟨hsum, hlim⟩ := tendsto_infiniteHorizonMap_of_isUEFWith huef u_seq
  refine ⟨hnorm_bd, ?_, ?_⟩
  · change Summable (fun k : ℕ ↦
      S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.assocSLS.B (u_seq k)))
    simpa only [hterm_eq] using hsum
  · change Filter.Tendsto (fun t : ℕ ↦ H (pastWord u_seq (t + 1))) Filter.atTop
      (nhds (H [] + ∑' k : ℕ,
        S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.assocSLS.B (u_seq k))))
    simpa only [hterm_eq, infiniteHorizonMap] using hlim

private lemma sas_state_pastWord_eq (S : SAS U n ny) (u_seq : ℕ → U) (x : Fin n → ℝ) (m : ℕ) :
    S.toSSR.state x (pastWord u_seq m) =
      wordProd S.A (pastWord u_seq m) *ᵥ x +
        ∑ k ∈ Finset.range m, wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k) := by
  induction m generalizing x with
  | zero => simp [pastWord_zero, wordProd_nil]
  | succ m ih =>
    rw [pastWord_succ, SSR.state_cons, SAS.toSSR_f, ih, wordProd_cons,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Finset.sum_range_succ]
    abel

/-- Echo-state / fading-memory infinite-horizon limit in the explicit drift form `(b_u, d)`:
for a GUES SAS `S` realizing `H`, `H (pastWord u_seq (t + 1))` converges to
`S.d + ∑' k, S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k))`. -/
theorem echo_limit_b_of_isGUESWith {S : SAS U n ny} {H : List U → Fin ny → ℝ} {β : ℝ}
    (hreal : S.Realizes H) (hgues : S.IsGUESWith β) (u_seq : ℕ → U) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ,
      euclidNorm (S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k))) ≤ K * β ^ k) ∧
    Summable (fun k : ℕ ↦
      S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k))) ∧
    Filter.Tendsto (fun t : ℕ ↦ H (pastWord u_seq (t + 1))) Filter.atTop
      (nhds (S.d + ∑' k : ℕ,
        S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k)))) := by
  obtain ⟨hβ0, hβ1, ⟨M, hM0, hB⟩, Cg, hCg1, hAw⟩ := (SLS.isGUESWith_def S.assocSLS β).mp hgues
  have hAw' : ∀ w : List U, l2Norm (wordProd S.A w) ≤ Cg * β ^ w.length := fun w ↦ by
    simpa [SAS.assocSLS_A_eq] using hAw w
  let Mb : ℝ := M + Cg * β * euclidNorm S.x₀ + euclidNorm S.x₀
  have hMb0 : 0 ≤ Mb := by
    have hx := euclidNorm_nonneg S.x₀; positivity
  have hb_bd : ∀ u : U, euclidNorm (S.b u) ≤ Mb := fun u ↦ by
    have hbu : S.b u = S.assocSLS.B u - S.A u *ᵥ S.x₀ + S.x₀ := by
      rw [SAS.assocSLS_B]; abel
    have hAu : l2Norm (S.A u) ≤ Cg * β := by
      simpa [wordProd_singleton] using hAw' [u]
    have hAx : euclidNorm (S.A u *ᵥ S.x₀) ≤ Cg * β * euclidNorm S.x₀ :=
      (l2Norm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hAu (euclidNorm_nonneg _))
    rw [hbu]
    refine (euclidNorm_add_le _ _).trans ?_
    refine add_le_add ((euclidNorm_sub_le _ _).trans (add_le_add (hB u) hAx)) le_rfl
  let K : ℝ := l2Norm S.C * Cg * Mb
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (l2Norm_nonneg _) (by linarith)) hMb0
  have hterm_bd : ∀ k : ℕ,
      euclidNorm (S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k))) ≤ K * β ^ k :=
    fun k ↦ by
      have h1 := l2Norm_mulVec S.C (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k))
      have h2 := l2Norm_mulVec (wordProd S.A (pastWord u_seq k)) (S.b (u_seq k))
      have hAk : l2Norm (wordProd S.A (pastWord u_seq k)) ≤ Cg * β ^ k := by
        simpa [pastWord_length] using hAw' (pastWord u_seq k)
      have h3 : l2Norm (wordProd S.A (pastWord u_seq k)) * euclidNorm (S.b (u_seq k)) ≤
          Cg * β ^ k * Mb :=
        mul_le_mul hAk (hb_bd (u_seq k)) (euclidNorm_nonneg _)
          (mul_nonneg (by linarith) (pow_nonneg hβ0.le k))
      exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (l2Norm_nonneg _))).trans_eq
        (by simp only [K]; ring)
  have hsum : Summable (fun k : ℕ ↦
      S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k))) :=
    ((summable_geometric_of_lt_one hβ0.le hβ1).mul_left K).of_norm_bounded fun k ↦
      (norm_le_euclidNorm _).trans (hterm_bd k)
  refine ⟨⟨K, hK0, hterm_bd⟩, hsum, ?_⟩
  have heq : (fun t : ℕ ↦ H (pastWord u_seq (t + 1))) = fun t : ℕ ↦
      S.C *ᵥ (wordProd S.A (pastWord u_seq (t + 1)) *ᵥ S.x₀) +
        (S.d + ∑ k ∈ Finset.range (t + 1),
          S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k))) := by
    ext t i
    have ht := congrFun ((SAS.realizes_def S H).mp hreal (pastWord u_seq (t + 1))) i
    rw [sas_state_pastWord_eq, Matrix.mulVec_add] at ht
    have hmsum : S.C *ᵥ (∑ k ∈ Finset.range (t + 1),
          wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k)) =
        ∑ k ∈ Finset.range (t + 1), S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k)) :=
      map_sum S.C.mulVecLin _ _
    rw [hmsum] at ht
    simpa [Pi.add_apply, add_assoc, add_left_comm, add_comm] using ht
  have htrans : Filter.Tendsto
      (fun t : ℕ ↦ S.C *ᵥ (wordProd S.A (pastWord u_seq (t + 1)) *ᵥ S.x₀))
      Filter.atTop (nhds 0) := by
    let K₀ : ℝ := l2Norm S.C * Cg * euclidNorm S.x₀
    have hK₀_bd : ∀ t : ℕ,
        ‖S.C *ᵥ (wordProd S.A (pastWord u_seq (t + 1)) *ᵥ S.x₀)‖ ≤ K₀ * β ^ (t + 1) :=
      fun t ↦ by
        refine (norm_le_euclidNorm _).trans ?_
        have h1 := l2Norm_mulVec S.C (wordProd S.A (pastWord u_seq (t + 1)) *ᵥ S.x₀)
        have h2 := l2Norm_mulVec (wordProd S.A (pastWord u_seq (t + 1))) S.x₀
        have hAt : l2Norm (wordProd S.A (pastWord u_seq (t + 1))) ≤ Cg * β ^ (t + 1) := by
          simpa [pastWord_length] using hAw' (pastWord u_seq (t + 1))
        refine (h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_right hAt (euclidNorm_nonneg _)))
          (l2Norm_nonneg _))).trans_eq (by simp only [K₀]; ring)
    have htend0 : Filter.Tendsto (fun t : ℕ ↦ K₀ * β ^ (t + 1)) Filter.atTop (nhds 0) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul K₀
      rw [mul_zero] at hp
      exact hp.comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
        (fun _ ↦ norm_nonneg _) hK₀_bd)
  have htail : Filter.Tendsto (fun t : ℕ ↦ S.d + ∑ k ∈ Finset.range (t + 1),
      S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k)))
      Filter.atTop (nhds (S.d + ∑' k : ℕ,
        S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k)))) :=
    tendsto_const_nhds.add (hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
  rw [heq]; simpa using htrans.add htail

/-- Counterexample witnessing that `\label{rem:echo_fading}` (`L1471`) omits the constant readout
offset `S.d`: a genuine 1D minimal GUES SAS with `d = 1` and `b = 0` whose finite-horizon
outputs converge to `1 ≠ 0 = ∑' k, S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k))`. -/
theorem echo_fading_d_counterexample :
    ∃ (S : SAS Unit 1 1) (H : List Unit → Fin 1 → ℝ) (u_seq : ℕ → Unit) (L : Fin 1 → ℝ),
      S.Realizes H ∧ S.IsMinimal H ∧ S.IsGUESWith (1 / 2) ∧ IsUF H ∧
        Filter.Tendsto (fun t : ℕ ↦ H (pastWord u_seq (t + 1))) Filter.atTop (nhds L) ∧
        L ≠ ∑' k : ℕ, S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k)) := by
  let S : SAS Unit 1 1 :=
    { A := 0, b := 0, x₀ := fun _ ↦ 1, C := 1, d := fun _ ↦ 1 }
  let H : List Unit → Fin 1 → ℝ := fun w ↦ S.C *ᵥ S.toSSR.state S.x₀ w + S.d
  let u_seq : ℕ → Unit := fun _ ↦ ()
  let L : Fin 1 → ℝ := fun _ ↦ 1
  have hreal : S.Realizes H := (SAS.realizes_def S H).mpr fun _ ↦ rfl
  have hcons : ∀ (u : Unit) (w : List Unit), H (u :: w) = L := fun u w ↦ by
    have hstate0 : S.toSSR.state 0 w = 0 := by
      induction w with
      | nil => rfl
      | cons v w ih => simp [SSR.state_cons, SAS.toSSR_f, S, ih]
    have hst : S.toSSR.state S.x₀ (u :: w) = 0 := by
      rw [SSR.state_cons, SAS.toSSR_f]
      simpa [S] using hstate0
    ext i; simp [H, hst, S, L]
  have hnil : H [] = fun _ ↦ 2 := by
    ext i; simp [H, S]; norm_num
  have hmin : S.IsMinimal H := by
    rw [SAS.isMinimal_def]
    refine ⟨hreal, fun {n'} S' hS' ↦ ?_⟩
    rw [SAS.realizes_def] at hS'
    rcases Nat.eq_zero_or_pos n' with rfl | hn'
    · have h0 : H [] = H [()] := by
        have h1 := hS' []; have h2 := hS' [()]
        have hs1 : S'.toSSR.state S'.x₀ [] = 0 := Subsingleton.elim _ _
        have hs2 : S'.toSSR.state S'.x₀ [()] = 0 := Subsingleton.elim _ _
        rw [h1, h2, hs1, hs2]
      have hbad := congrFun h0 0
      rw [hnil, hcons () []] at hbad
      norm_num [L] at hbad
    · exact hn'
  have hgues : S.IsGUESWith (1 / 2) := by
    rw [SAS.isGUESWith_def, SLS.isGUESWith_def]
    refine ⟨by norm_num, by norm_num, ⟨1, zero_le_one, fun u ↦ ?_⟩, 1, le_rfl, fun w ↦ ?_⟩
    · have hBu : S.assocSLS.B u = fun _ ↦ -1 := by
        ext i; simp [SAS.assocSLS_B, S]
      rw [hBu, euclidNorm_eq_sqrt_sum_sq]; norm_num
    · cases w with
      | nil => simp [wordProd_nil]
      | cons u v =>
        have hAu : S.assocSLS.A u = 0 := by rw [SAS.assocSLS_A]; rfl
        rw [wordProd_cons, hAu, Matrix.mul_zero, l2Norm_zero]
        positivity
  have huef : IsUEFWith H (1 / 2) := by
    refine ⟨by norm_num, by norm_num, 1, one_pos, fun v w ↦ ?_⟩
    cases v with
    | nil =>
      cases w with
      | nil => simp
      | cons u w' =>
        have hlen : ([] : List Unit).length = 0 := rfl
        rw [List.append_nil, hcons u w', hnil, hlen, pow_zero, mul_one]
        have hsub : L - (fun _ : Fin 1 ↦ (2 : ℝ)) = fun _ ↦ -1 := by
          ext i; simp [L]; norm_num
        rw [hsub, euclidNorm_eq_sqrt_sum_sq]; norm_num
    | cons u v' =>
      obtain ⟨u', w', hww⟩ : ∃ u' w', w ++ u :: v' = u' :: w' := by
        cases w with
        | nil => exact ⟨u, v', rfl⟩
        | cons a as => exact ⟨a, as ++ u :: v', rfl⟩
      rw [hww, hcons u' w', hcons u v', sub_self, euclidNorm_zero]
      positivity
  have hlim : Filter.Tendsto (fun t : ℕ ↦ H (pastWord u_seq (t + 1))) Filter.atTop (nhds L) := by
    have heq : (fun t : ℕ ↦ H (pastWord u_seq (t + 1))) = fun _ ↦ L := funext fun t ↦ by
      rw [pastWord_succ, hcons]
    rw [heq]; exact tendsto_const_nhds
  have htsum : (∑' k : ℕ, S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k))) = 0 := by
    simp [S]
  refine ⟨S, H, u_seq, L, hreal, hmin, hgues, huef.isUF, hlim, ?_⟩
  rw [htsum]; intro hL; have h0 := congrFun hL 0; norm_num [L] at h0

end SASStability

end

end Papers.arxiv_2607_03849
