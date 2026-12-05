module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Van Khu Vu, "Near-Optimal
   Covering Sequences", arXiv:2606.29236, https://arxiv.org/abs/2606.29236. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29236.MainTheorem

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Prod

/-!
# Two-Dimensional Covering Sequences and Constant-Factor Area Bounds

This module formalizes the two-dimensional covering sequences, their minimum area
$\mathcal{L}_q^{(2)}(m, n, R)$, the 2D sphere-covering lower bound (`main_v8.tex:244-268`), an
explicit 1D-to-2D folding construction with constant-factor area loss, and the resulting
two-dimensional constant-factor upper bound (`main_v8.tex:303-310`) of Hoang Ta and Van Khu Vu,
*Near-Optimal Covering Sequences* (`arXiv:2606.29236`).

## Main declarations

* `window2D`, `IsCoveringSequence2D`, `coveringSequence2DMinArea` ($\mathcal{L}_q^{(2)}(m, n, R)$).
* `sphere_covering_lower_bound_2d` ($q^{mn} / V_q(mn, R) \le \mathcal{L}_q^{(2)}(m, n, R)$).
* `coveringSequence2DMinArea_le_folding`
  ($\mathcal{L}_q^{(2)}(m, n, R) \le 2 \mathcal{L}_q(mn, R) + 4 mn$).
* `coveringSequence2DMinArea_upper_bound` (constant-factor 2D area bound matching
  $q^{mn} / V_q(mn, R)$ and $q^{mn} / (mn)^R$ for all sufficiently large $m n$).
-/

public section

namespace Papers.arxiv_2606_29236

open Finset Filter InformationTheory TauCeti

/-! ### Doubly periodic arrays and 2D covering sequences (`main_v8.tex:244-268`) -/

section TwoDimDefs

/-- The `m × n` cyclic window $A[(i, j); m, n]$ of a doubly periodic `M × N` array
`A : ZMod M × ZMod N → α` at phase `(i, j)`. -/
def window2D {M N : ℕ} {α : Type*} (A : ZMod M × ZMod N → α)
    (i : ZMod M) (j : ZMod N) (m n : ℕ) : Fin m × Fin n → α :=
  fun rs ↦ A (i + (rs.1.1 : ZMod M), j + (rs.2.1 : ZMod N))

/-- Pointwise evaluation of `window2D`. -/
@[simp]
theorem window2D_apply {M N : ℕ} {α : Type*} (A : ZMod M × ZMod N → α)
    (i : ZMod M) (j : ZMod N) (m n : ℕ) (rs : Fin m × Fin n) :
    window2D A i j m n rs = A (i + (rs.1.1 : ZMod M), j + (rs.2.1 : ZMod N)) := by
  rfl

/-- A doubly periodic `M × N` array `A` (`1 ≤ M`, `1 ≤ N`) over `α` is an `(m × n, R)`-covering
2D sequence if every `m × n` target array `Y : Fin m × Fin n → α` lies within Hamming distance
`R` of some window $A[(i, j); m, n]$ (`main_v8.tex:256`). -/
def IsCoveringSequence2D {M N : ℕ} {α : Type*} [DecidableEq α]
    (A : ZMod M × ZMod N → α) (m n R : ℕ) : Prop :=
  1 ≤ M ∧ 1 ≤ N ∧ ∀ Y : Fin m × Fin n → α, ∃ i : ZMod M, ∃ j : ZMod N,
    hammingDist Y (window2D A i j m n) ≤ R

/-- Definitional unfolding of `IsCoveringSequence2D`. -/
theorem isCoveringSequence2D_def {M N : ℕ} {α : Type*} [DecidableEq α]
    (A : ZMod M × ZMod N → α) (m n R : ℕ) :
    IsCoveringSequence2D A m n R ↔
      1 ≤ M ∧ 1 ≤ N ∧ ∀ Y : Fin m × Fin n → α, ∃ i : ZMod M, ∃ j : ZMod N,
        hammingDist Y (window2D A i j m n) ≤ R := by
  rfl

/-- The minimum area $\mathcal{L}_q^{(2)}(m, n, R)$ of a `q`-ary `(m × n, R)`-covering 2D
sequence over `ZMod q` (`main_v8.tex:258-260`). -/
noncomputable def coveringSequence2DMinArea (q m n R : ℕ) : ℕ :=
  sInf { area : ℕ | ∃ (M N : ℕ) (A : ZMod M × ZMod N → ZMod q),
    M * N = area ∧ IsCoveringSequence2D A m n R }

/-- Definitional unfolding of `coveringSequence2DMinArea`. -/
theorem coveringSequence2DMinArea_def (q m n R : ℕ) :
    coveringSequence2DMinArea q m n R =
      sInf { area : ℕ | ∃ (M N : ℕ) (A : ZMod M × ZMod N → ZMod q),
        M * N = area ∧ IsCoveringSequence2D A m n R } := by
  rfl

/-- Any `(m × n, R)`-covering 2D sequence of period `M × N` gives an upper bound `≤ M * N` on
$\mathcal{L}_q^{(2)}(m, n, R)$. -/
theorem coveringSequence2DMinArea_le {q M N m n R : ℕ} {A : ZMod M × ZMod N → ZMod q}
    (hA : IsCoveringSequence2D A m n R) :
    coveringSequence2DMinArea q m n R ≤ M * N := by
  rw [coveringSequence2DMinArea_def]
  exact Nat.sInf_le ⟨M, N, A, rfl, hA⟩

end TwoDimDefs

/-! ### 1D-to-2D folding construction and 2D sphere-covering lower bound -/

section FoldingAndBounds

/-- Explicit 1D-to-2D folding: any `q`-ary `(m * n, R)`-covering sequence `S` of length `L ≥ 1`
(with `1 ≤ m`, `1 ≤ n`) folds into an `(m × n, R)`-covering 2D sequence of period
$M \times N$ where $M = \lceil L / n \rceil + m$ and $N = 2n - 1$, hence area at most
$2 L + 4 m n$. -/
theorem exists_isCoveringSequence2D_of_isCoveringSequence {q m n R : ℕ} [NeZero q]
    (hm : 1 ≤ m) (hn : 1 ≤ n) {S : List (ZMod q)}
    (hS : InformationTheory.IsCoveringSequence S (m * n) R) :
    ∃ (M N : ℕ) (A : ZMod M × ZMod N → ZMod q),
      IsCoveringSequence2D A m n R ∧ M * N ≤ 2 * S.length + 4 * (m * n) := by
  have hL_pos : 0 < S.length := List.length_pos_of_ne_nil hS.1
  let M₀ : ℕ := (S.length + n - 1) / n
  let M : ℕ := M₀ + m
  let N : ℕ := 2 * n - 1
  have hM_pos : 1 ≤ M := hm.trans (Nat.le_add_left m M₀)
  have hN_pos : 1 ≤ N := by dsimp only [N]; omega
  have : NeZero M := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  let A : ZMod M × ZMod N → ZMod q := fun uv ↦
    S[(n * uv.1.val + uv.2.val) % S.length]'(Nat.mod_lt _ hL_pos)
  refine ⟨M, N, A, ⟨hM_pos, hN_pos, fun Y ↦ ?_⟩, ?_⟩
  · let y : Fin (m * n) → ZMod q := fun p ↦ Y (finProdFinEquiv.symm p)
    obtain ⟨w, ⟨t, rfl⟩, hdist⟩ := (InformationTheory.isCoveringSequence_iff.mp hS).2 y
    let u₀ : ℕ := t.1 / n
    let v₀ : ℕ := t.1 % n
    have hu₀_lt : u₀ < M₀ := by
      dsimp only [u₀, M₀]
      have ht_lt : t.1 < S.length := t.2
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have h1 : n * ((S.length + n - 1) / n) + (S.length + n - 1) % n = S.length + n - 1 :=
        Nat.div_add_mod (S.length + n - 1) n
      have h2 : (S.length + n - 1) % n < n := Nat.mod_lt _ (by omega)
      have hge : S.length ≤ (S.length + n - 1) / n * n := by
        rw [Nat.mul_comm]
        omega
      omega
    have hv₀_lt : v₀ < n := Nat.mod_lt t.1 (by omega)
    refine ⟨(u₀ : ZMod M), (v₀ : ZMod N), ?_⟩
    have hwin_eq : ∀ rs : Fin m × Fin n,
        window2D A (u₀ : ZMod M) (v₀ : ZMod N) m n rs =
          InformationTheory.cyclicTuple S (m * n) t (finProdFinEquiv rs) := by
      intro rs
      rw [window2D_apply, InformationTheory.cyclicTuple_apply]
      dsimp only [A]
      have hu_lt : u₀ + rs.1.1 < M := by dsimp only [M]; omega
      have hv_lt : v₀ + rs.2.1 < N := by dsimp only [N]; omega
      have hu_val : ((u₀ : ZMod M) + (rs.1.1 : ZMod M)).val = u₀ + rs.1.1 := by
        rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt]
      have hv_val : ((v₀ : ZMod N) + (rs.2.1 : ZMod N)).val = v₀ + rs.2.1 := by
        rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hv_lt]
      rw [hu_val, hv_val]
      congr 1
      have hfin : (finProdFinEquiv rs : ℕ) = n * rs.1.1 + rs.2.1 := by
        change rs.2.1 + n * rs.1.1 = n * rs.1.1 + rs.2.1
        ring
      have hdiv_t : n * u₀ + v₀ = t.1 := Nat.div_add_mod t.1 n
      have harg : n * (u₀ + rs.1.1) + (v₀ + rs.2.1) = t.1 + (finProdFinEquiv rs : ℕ) := by
        rw [hfin]
        linarith
      rw [harg]
    have hdist_eq : hammingDist Y (window2D A (u₀ : ZMod M) (v₀ : ZMod N) m n) =
        hammingDist y (InformationTheory.cyclicTuple S (m * n) t) := by
      rw [hammingDist, hammingDist]
      refine Finset.card_bij (fun rs _ ↦ finProdFinEquiv rs)
        (fun rs hrs ↦ ?_)
        (fun _ _ _ _ h ↦ finProdFinEquiv.injective h)
        (fun p hp ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs ⊢
        rw [← hwin_eq rs]
        dsimp only [y]
        rw [finProdFinEquiv.symm_apply_apply]
        exact hrs
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨finProdFinEquiv.symm p, ?_, finProdFinEquiv.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hwin_eq, finProdFinEquiv.apply_symm_apply]
        exact hp
    rw [hdist_eq]
    exact hdist
  · have hM₀_mul : n * M₀ ≤ S.length + n - 1 := Nat.mul_div_le (S.length + n - 1) n
    have hN_le : N ≤ 2 * n := by dsimp only [N]; omega
    calc M * N
        ≤ M * (2 * n) := Nat.mul_le_mul_left M hN_le
      _ = 2 * (n * M₀) + 2 * (m * n) := by dsimp only [M]; ring
      _ ≤ 2 * (S.length + n - 1) + 2 * (m * n) := by omega
      _ ≤ 2 * S.length + 2 * n + 2 * (m * n) := by omega
      _ ≤ 2 * S.length + 4 * (m * n) := by
          have hnm : n ≤ m * n := Nat.le_mul_of_pos_left n hm
          omega

/-- Folding upper bound on $\mathcal{L}_q^{(2)}(m, n, R)$ for `q ≥ 1`, `m ≥ 1`, `n ≥ 1`:
$\mathcal{L}_q^{(2)}(m, n, R) \le 2 \mathcal{L}_q(m n, R) + 4 m n$. -/
theorem coveringSequence2DMinArea_le_folding {q m n R : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    coveringSequence2DMinArea q m n R ≤
      2 * coveringSequenceMinLength q (m * n) R + 4 * (m * n) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨S, hlen, hS⟩ := exists_isCoveringSequence_length_eq q (m * n) R
  obtain ⟨M, N, A, hA, harea⟩ := exists_isCoveringSequence2D_of_isCoveringSequence hm hn hS
  rw [hlen] at harea
  exact (coveringSequence2DMinArea_le hA).trans harea

/-- The 2D sphere-covering lower bound (`main_v8.tex:262-268`): for `q ≥ 1`, `m ≥ 1`, `n ≥ 1`,
$q^{mn} / V_q(mn, R) \le \mathcal{L}_q^{(2)}(m, n, R)$. -/
theorem sphere_covering_lower_bound_2d {q m n R : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (q : ℝ) ^ (m * n) / (TauCeti.hammingBallVolume q (m * n) R : ℝ) ≤
      (coveringSequence2DMinArea q m n R : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hnonempty : { area : ℕ | ∃ (M N : ℕ) (A : ZMod M × ZMod N → ZMod q),
      M * N = area ∧ IsCoveringSequence2D A m n R }.Nonempty := by
    obtain ⟨S, hS⟩ := exists_isCoveringSequence q (m * n) R
    obtain ⟨M, N, A, hA, _⟩ := exists_isCoveringSequence2D_of_isCoveringSequence hm hn hS
    exact ⟨M * N, M, N, A, rfl, hA⟩
  obtain ⟨M, N, A, hMN, hM, hN, hcov⟩ := Nat.sInf_mem hnonempty
  have : NeZero M := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  let e := finProdFinEquiv (m := m) (n := n)
  let C : Set (Fin (m * n) → ZMod q) :=
    Set.range fun ij : ZMod M × ZMod N ↦ fun p ↦ window2D A ij.1 ij.2 m n (e.symm p)
  have hCne : C.Nonempty := ⟨_, ⟨(0, 0), rfl⟩⟩
  have hCrad : TauCeti.coveringRadius C ≤ R := by
    rw [TauCeti.coveringRadius_le_iff hCne]
    intro y
    obtain ⟨i, j, hij⟩ := hcov (fun rs ↦ y (e rs))
    refine ⟨fun p ↦ window2D A i j m n (e.symm p), ⟨(i, j), rfl⟩, ?_⟩
    rw [TauCeti.mem_hammingBall, hammingDist_comm]
    have hdist_eq : hammingDist y (fun p ↦ window2D A i j m n (e.symm p)) =
        hammingDist (fun rs ↦ y (e rs)) (window2D A i j m n) := by
      rw [hammingDist, hammingDist]
      refine Finset.card_bij (fun p _ ↦ e.symm p)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply] at hp ⊢
          exact hp)
        (fun _ _ _ _ h ↦ e.symm.injective h)
        (fun rs hrs ↦ ⟨e rs, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_apply] at hrs ⊢
          exact hrs, e.symm_apply_apply rs⟩)
    rw [hdist_eq]
    exact hij
  have hCcard : Nat.card C ≤ M * N := by
    have hsurj : Function.Surjective
        (fun ij : ZMod M × ZMod N ↦
          (⟨fun p ↦ window2D A ij.1 ij.2 m n (e.symm p), ⟨ij, rfl⟩⟩ : C)) := by
      rintro ⟨_, ij, rfl⟩
      exact ⟨ij, rfl⟩
    calc Nat.card C
        ≤ Nat.card (ZMod M × ZMod N) := Nat.card_le_card_of_surjective _ hsurj
      _ = M * N := by simp [ZMod.card]
  have hbound := InformationTheory.sphere_covering_bound_real (α := ZMod q) hCne hCrad
    (by simpa [ZMod.card] using TauCeti.hammingBallVolume_pos q (m * n) R)
  rw [coveringSequence2DMinArea_def, ← hMN]
  calc (q : ℝ) ^ (m * n) / (TauCeti.hammingBallVolume q (m * n) R : ℝ)
      ≤ (Nat.card C : ℝ) := by simpa [ZMod.card] using hbound
    _ ≤ ((M * N : ℕ) : ℝ) := by exact_mod_cast hCcard

/-- Two-dimensional consequence of the Main Theorem (`main_v8.tex:303-310`): for fixed `q ≥ 2` and
`R ≥ 1`, there exist constants `C₁, C₂ > 0` and a threshold `N₀` such that for all `m, n ≥ 1`
with `m * n ≥ N₀`,
$$\mathcal{L}_q^{(2)}(m, n, R) \le C_1 \frac{q^{mn}}{V_q(mn, R)}
  \qquad\text{and}\qquad
  \mathcal{L}_q^{(2)}(m, n, R) \le C_2 \frac{q^{mn}}{(mn)^R}.$$ -/
theorem coveringSequence2DMinArea_upper_bound (q R : ℕ) (hq : 2 ≤ q) (hR : 1 ≤ R) :
    (∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → N₀ ≤ m * n →
      (coveringSequence2DMinArea q m n R : ℝ) ≤
        C * ((q : ℝ) ^ (m * n) / (TauCeti.hammingBallVolume q (m * n) R : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → N₀ ≤ m * n →
      (coveringSequence2DMinArea q m n R : ℝ) ≤
        C * ((q : ℝ) ^ (m * n) / ((m * n : ℕ) : ℝ) ^ R)) := by
  have hmain := main_theorem q R hq hR
  obtain ⟨ε₁, hε₁_lim, hε₁_ev⟩ := hmain.1
  obtain ⟨ε₂, hε₂_lim, hε₂_ev⟩ := hmain.2
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hpow_dom : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ (R + 1)) / (q : ℝ) ^ N)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt (R + 1) hq_gt_one
  have h4N_le : ∀ᶠ N : ℕ in Filter.atTop, 4 * (N : ℝ) ≤ (q : ℝ) ^ N / (N : ℝ) ^ R := by
    filter_upwards [hpow_dom.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
      Filter.eventually_ge_atTop 1] with N hlt hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hNR_pos : (0 : ℝ) < (N : ℝ) ^ R := pow_pos hN_pos R
    have hqN_pos : (0 : ℝ) < (q : ℝ) ^ N := pow_pos (by positivity) N
    rw [le_div_iff₀ hNR_pos]
    have h1 : (N : ℝ) ^ (R + 1) < (1 / 4) * (q : ℝ) ^ N := (div_lt_iff₀ hqN_pos).mp hlt
    rw [pow_succ'] at h1
    linarith
  have hpart2 :
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → N₀ ≤ m * n →
        (coveringSequence2DMinArea q m n R : ℝ) ≤
          C * ((q : ℝ) ^ (m * n) / ((m * n : ℕ) : ℝ) ^ R) := by
    set C₀ : ℝ := 2 * (q : ℝ) ^ R * (R : ℝ) ^ (R + 1)
    have hC₀_pos : 0 < C₀ := by positivity
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        (coveringSequenceMinLength q N R : ℝ) ≤ (C₀ + 1) * ((q : ℝ) ^ N / (N : ℝ) ^ R) ∧
          4 * (N : ℝ) ≤ (q : ℝ) ^ N / (N : ℝ) ^ R := by
      filter_upwards [hε₁_ev, hε₁_lim.eventually (Iio_mem_nhds zero_lt_one), h4N_le]
        with N hL hε h4
      refine ⟨hL.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), h4⟩
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    refine ⟨2 * (C₀ + 1) + 1, by positivity, N₀, fun m n hm hn hmn ↦ ?_⟩
    have hfold : (coveringSequence2DMinArea q m n R : ℝ) ≤
        2 * (coveringSequenceMinLength q (m * n) R : ℝ) + 4 * ((m * n : ℕ) : ℝ) := by
      exact_mod_cast coveringSequence2DMinArea_le_folding (by omega) hm hn
    obtain ⟨hL, h4⟩ := hN₀ (m * n) hmn
    linarith
  have hpart1 :
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → N₀ ≤ m * n →
        (coveringSequence2DMinArea q m n R : ℝ) ≤
          C * ((q : ℝ) ^ (m * n) / (TauCeti.hammingBallVolume q (m * n) R : ℝ)) := by
    set C₀ : ℝ :=
      2 * (q : ℝ) ^ R * ((q : ℝ) - 1) ^ R * (R : ℝ) ^ (R + 1) / (Nat.factorial R : ℝ)
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hC₀_pos : 0 < C₀ := div_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (pow_pos (by linarith) R)) (pow_pos (by linarith) R))
      (pow_pos (Nat.cast_pos.mpr hR) (R + 1))) (Nat.cast_pos.mpr (Nat.factorial_pos R))
    have h4N_vol : ∀ᶠ N : ℕ in Filter.atTop,
        4 * (N : ℝ) ≤ (q : ℝ) ^ N / (TauCeti.hammingBallVolume q N R : ℝ) := by
      have hvol_lim := tendsto_hammingBallVolume_div q R hq hR
      set c : ℝ := ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ)
      have hc_pos : 0 < c := div_pos (pow_pos (by linarith) R)
        (Nat.cast_pos.mpr (Nat.factorial_pos R))
      have hsmall : ∀ᶠ N : ℕ in Filter.atTop,
          (N : ℝ) ^ (R + 1) / (q : ℝ) ^ N < 1 / (8 * c) :=
        hpow_dom.eventually (Iio_mem_nhds (by positivity))
      filter_upwards [hvol_lim.eventually (Iio_mem_nhds one_lt_two), hsmall,
        Filter.eventually_ge_atTop 1] with N hvol hlt hN1
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hNR_pos : (0 : ℝ) < (N : ℝ) ^ R := pow_pos hN_pos R
      have hqN_pos : (0 : ℝ) < (q : ℝ) ^ N := pow_pos (by positivity) N
      have hV_pos : (0 : ℝ) < (TauCeti.hammingBallVolume q N R : ℝ) :=
        Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos q N R)
      have hV_ub : (TauCeti.hammingBallVolume q N R : ℝ) ≤ 2 * c * (N : ℝ) ^ R := by
        have := (div_lt_iff₀ (mul_pos hc_pos hNR_pos)).mp hvol
        linarith
      have h1 : (N : ℝ) ^ (R + 1) < (1 / (8 * c)) * (q : ℝ) ^ N := (div_lt_iff₀ hqN_pos).mp hlt
      rw [le_div_iff₀ hV_pos]
      have h2 : 4 * (N : ℝ) * (TauCeti.hammingBallVolume q N R : ℝ) ≤
          4 * (N : ℝ) * (2 * c * (N : ℝ) ^ R) :=
        mul_le_mul_of_nonneg_left hV_ub (by positivity)
      have h3 : 4 * (N : ℝ) * (2 * c * (N : ℝ) ^ R) = 8 * c * (N : ℝ) ^ (R + 1) := by
        rw [pow_succ']; ring
      have h4 : 8 * c * (N : ℝ) ^ (R + 1) < (q : ℝ) ^ N := by
        have hmul := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 8 * c by positivity)
        have hcancel : 8 * c * (1 / (8 * c) * (q : ℝ) ^ N) = (q : ℝ) ^ N := by
          field_simp [hc_pos.ne']
        linarith
      linarith
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        (coveringSequenceMinLength q N R : ℝ) ≤
          (C₀ + 1) * ((q : ℝ) ^ N / (TauCeti.hammingBallVolume q N R : ℝ)) ∧
        4 * (N : ℝ) ≤ (q : ℝ) ^ N / (TauCeti.hammingBallVolume q N R : ℝ) := by
      filter_upwards [hε₂_ev, hε₂_lim.eventually (Iio_mem_nhds zero_lt_one), h4N_vol]
        with N hL hε h4
      refine ⟨hL.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), h4⟩
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    refine ⟨2 * (C₀ + 1) + 1, by positivity, N₀, fun m n hm hn hmn ↦ ?_⟩
    have hfold : (coveringSequence2DMinArea q m n R : ℝ) ≤
        2 * (coveringSequenceMinLength q (m * n) R : ℝ) + 4 * ((m * n : ℕ) : ℝ) := by
      exact_mod_cast coveringSequence2DMinArea_le_folding (by omega) hm hn
    obtain ⟨hL, h4⟩ := hN₀ (m * n) hmn
    linarith
  exact ⟨hpart1, hpart2⟩

end FoldingAndBounds

end Papers.arxiv_2606_29236
