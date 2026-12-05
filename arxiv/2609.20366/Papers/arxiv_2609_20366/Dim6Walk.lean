module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Erik Kalviainen, J. Shallit,
   "Brown-Gerver-Ramsey Theorems in Small Dimensions", arXiv:2609.20366,
   https://arxiv.org/abs/2609.20366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2609_20366.WeakAbelian

/-!
# Dimension-6 Standard-Basis Walk Avoiding Three Collinear Points (`arXiv:2609.20366`, Section 3)

Formalization of Section 3 of Stijn Cambie, Erik Kalviainen, and J. Shallit,
*Brown-Gerver-Ramsey Theorems in Small Dimensions* (`arXiv:2609.20366`, `shortversion9.tex`).

## Main declarations

- **State sequence and Gaussian lattice walk**:
  - `sigma6`: quaternary state sequence $\sigma_n \in \mathbb{Z}/4\mathbb{Z}$
    with $\sigma_0 = 0$, $\sigma_{2n} = -\sigma_n$, and $\sigma_{2n+1} = 1 - \sigma_n$.
  - `Papers.arxiv_2609_20366.gaussianUnitPow`, `Papers.arxiv_2609_20366.gaussianStep`,
    `Papers.arxiv_2609_20366.gaussianWalk`: Gaussian unit powers $i^r$, steps $u_n = i^{\sigma_n}$,
    and walk points $z_n = \sum_{r < n} u_r \in \mathbb{Z}[i]$, together with the dyadic
    identities `Papers.arxiv_2609_20366.gaussianStep_dyadic` and
    `Papers.arxiv_2609_20366.gaussianWalk_dyadic`.
- **Gaussian chord $2$-adic valuation (Lemma 4)**:
  - `Papers.arxiv_2609_20366.gaussianWalk_ne_of_sigma6_eq`,
    `Papers.arxiv_2609_20366.padicValInt_norm_gaussianWalk_sub`,
    `Papers.arxiv_2609_20366.padicValNat_norm_gaussianWalk_sub`: for $m < n$ with
    $\sigma_m = \sigma_n$, we have $z_n \neq z_m$ and $\nu_2(|z_n - z_m|^2) = \nu_2(n - m)$.
- **Auxiliary walk and Theorem 3**:
  - `Papers.arxiv_2609_20366.delta6`, `Papers.arxiv_2609_20366.delta6_two_mul`,
    `Papers.arxiv_2609_20366.delta6_two_mul_add_one`,
    `Papers.arxiv_2609_20366.delta6_eq_one_or_two`:
    increment sequence $\delta_n = \sigma_{n+1} - \sigma_n \in \{1, 2\}$.
  - `Papers.arxiv_2609_20366.dOffset`, `Papers.arxiv_2609_20366.cOffset`,
    `Papers.arxiv_2609_20366.auxPoint6`, `Papers.arxiv_2609_20366.auxPoint6_injective`,
    `Papers.arxiv_2609_20366.auxPoint6_no_three_collinear`:
    the $5$-dimensional auxiliary walk $R_n = (d_{\sigma_n}, z_n + c_{\sigma_n}, n)$ and proof
    that no three points of $(R_n)$ are collinear.
  - `Papers.arxiv_2609_20366.stepPair6`, `Papers.arxiv_2609_20366.step6`,
    `Papers.arxiv_2609_20366.walk6`, `Papers.arxiv_2609_20366.stepVec6`,
    `Papers.arxiv_2609_20366.linearMap6`, `Papers.arxiv_2609_20366.linearMap6_toRealVec_walk6`,
    `Papers.arxiv_2609_20366.isStdBasisWalk_walk6`,
    `Papers.arxiv_2609_20366.walk6_no_three_collinear`,
    `Papers.arxiv_2609_20366.exists_walk6_no_three_collinear`: lifting $R_n$ via a linear map
    $\mathbb{R}^6 \to \mathbb{R}^5$ to an infinite standard-basis walk in $\mathbb{N}^6$
    avoiding three collinear points.
- **Morphic word formulation (Corollary 5)**:
  - `Papers.arxiv_2609_20366.gammaMorphism`, `Papers.arxiv_2609_20366.tau6`,
    `Papers.arxiv_2609_20366.isProlongable_gammaMorphism`, `Papers.arxiv_2609_20366.dim6Word`:
    $2$-uniform prolongable morphism $\gamma$ on `Fin 8` and coding $\tau : \mathrm{Fin}\,8 \to
    \mathrm{Fin}\,6$.
  - `Papers.arxiv_2609_20366.piPair`, `Papers.arxiv_2609_20366.piPair_gammaMorphism_fixedPoint`,
    `Papers.arxiv_2609_20366.perm6`, `Papers.arxiv_2609_20366.perm6_dim6Word`: identification of
    the fixed point of $\gamma$ with $(\sigma_n, \sigma_{n+1})$ and coordinate-permutation match
    with `step6`.
  - `Papers.arxiv_2609_20366.dim6Word_avoids_weakAbelianSquares`,
    `Papers.arxiv_2609_20366.dim6Word_walk_no_three_collinear`,
    `Papers.arxiv_2609_20366.infPrefix_dim6Word_32`: proof that `dim6Word` is weakly abelian
    squarefree, its walk avoids three collinear points, and verification of its $32$-letter prefix.

## Source correspondence

- `shortversion9.tex`, Section 3: state recurrence, Gaussian walk and dyadic identities, Lemma 4
  (Gaussian chord $2$-adic valuation), increment sequence, shadow-step collapse (Figure 1),
  Theorem 3, and Corollary 5.
-/

@[expose] public section

namespace Papers.arxiv_2609_20366

/-! ### State Sequence and Gaussian Lattice Walk -/

/-- Quaternary state sequence `σ_n ∈ ZMod 4` defined by `σ_0 = 0`, `σ_{2n} = -σ_n`, and
`σ_{2n+1} = 1 - σ_n`. -/
def sigma6 (n : ℕ) : ZMod 4 :=
  if hn : n = 0 then 0
  else if n % 2 = 0 then -sigma6 (n / 2)
  else 1 - sigma6 (n / 2)
termination_by n
decreasing_by all_goals exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

/-- Definitional recurrence for `sigma6`. -/
theorem sigma6_def (n : ℕ) :
    sigma6 n =
      if n = 0 then 0 else if n % 2 = 0 then -sigma6 (n / 2) else 1 - sigma6 (n / 2) := by
  conv_lhs => rw [sigma6]
  split_ifs <;> rfl

/-- Initial value `sigma6 0 = 0`. -/
@[simp, grind =]
theorem sigma6_zero : sigma6 0 = 0 := by
  rw [sigma6_def]
  simp

/-- Even-index recurrence `sigma6 (2 * n) = -sigma6 n` for all `n : ℕ` (including `n = 0`). -/
theorem sigma6_two_mul (n : ℕ) : sigma6 (2 * n) = -sigma6 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [sigma6_def]
    have h0 : 2 * n ≠ 0 := by omega
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    simp [h0, hmod, hdiv]

/-- Odd-index recurrence `sigma6 (2 * n + 1) = 1 - sigma6 n` for all `n : ℕ`. -/
theorem sigma6_two_mul_add_one (n : ℕ) : sigma6 (2 * n + 1) = 1 - sigma6 n := by
  rw [sigma6_def]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hdiv]

/-- Value `sigma6 1 = 1`. -/
@[simp, grind =]
theorem sigma6_one : sigma6 1 = 1 := by
  simpa using sigma6_two_mul_add_one 0

/-- Gaussian unit power `i ^ r` for `r : ZMod 4`, mapping `0 ↦ 1`, `1 ↦ i`, `2 ↦ -1`,
`3 ↦ -i`. -/
def gaussianUnitPow (r : ZMod 4) : GaussianInt :=
  match r.val with
  | 0 => 1
  | 1 => ⟨0, 1⟩
  | 2 => -1
  | _ => ⟨0, -1⟩

/-- Definitional unfolding of `gaussianUnitPow`. -/
theorem gaussianUnitPow_def (r : ZMod 4) :
    gaussianUnitPow r =
      match r.val with
      | 0 => 1
      | 1 => ⟨0, 1⟩
      | 2 => -1
      | _ => ⟨0, -1⟩ := rfl

@[simp, grind =]
theorem gaussianUnitPow_zero : gaussianUnitPow 0 = 1 := rfl

@[simp, grind =]
theorem gaussianUnitPow_one : gaussianUnitPow 1 = ⟨0, 1⟩ := rfl

@[simp, grind =]
theorem gaussianUnitPow_two : gaussianUnitPow 2 = -1 := rfl

@[simp, grind =]
theorem gaussianUnitPow_three : gaussianUnitPow 3 = ⟨0, -1⟩ := rfl

/-- Negation in `ZMod 4` corresponds to conjugation of the Gaussian unit `gaussianUnitPow`. -/
theorem gaussianUnitPow_neg (r : ZMod 4) : gaussianUnitPow (-r) = star (gaussianUnitPow r) := by
  fin_cases r <;> rfl

/-- Complement `1 - r` in `ZMod 4` multiplies the conjugate Gaussian unit by `i`. -/
theorem gaussianUnitPow_one_sub (r : ZMod 4) :
    gaussianUnitPow (1 - r) = ⟨0, 1⟩ * star (gaussianUnitPow r) := by
  fin_cases r <;> rfl

private theorem gaussianUnitPow_re_add_im_emod_two (r : ZMod 4) :
    ((gaussianUnitPow r).re + (gaussianUnitPow r).im) % 2 = 1 := by
  fin_cases r <;> decide

/-- The `n`-th Gaussian unit step `u_n = i ^ (σ_n)`. -/
def gaussianStep (n : ℕ) : GaussianInt := gaussianUnitPow (sigma6 n)

/-- Definitional unfolding of `gaussianStep`. -/
theorem gaussianStep_def (n : ℕ) : gaussianStep n = gaussianUnitPow (sigma6 n) := rfl

@[simp, grind =]
theorem gaussianStep_zero : gaussianStep 0 = 1 := by
  simp [gaussianStep_def]

/-- Even-index step identity `u_{2n} = \overline{u_n}`. -/
theorem gaussianStep_two_mul (n : ℕ) : gaussianStep (2 * n) = star (gaussianStep n) := by
  rw [gaussianStep_def, sigma6_two_mul, gaussianUnitPow_neg, ← gaussianStep_def]

/-- Odd-index step identity `u_{2n+1} = i * \overline{u_n}`. -/
theorem gaussianStep_two_mul_add_one (n : ℕ) :
    gaussianStep (2 * n + 1) = ⟨0, 1⟩ * star (gaussianStep n) := by
  rw [gaussianStep_def, sigma6_two_mul_add_one, gaussianUnitPow_one_sub, ← gaussianStep_def]

/-- Dyadic step identity: for `ε < 2`, `u_{2n+ε} = i^ε * \overline{u_n}`. -/
theorem gaussianStep_dyadic {ε : ℕ} (hε : ε < 2) (n : ℕ) :
    gaussianStep (2 * n + ε) = (if ε = 0 then 1 else ⟨0, 1⟩) * star (gaussianStep n) := by
  interval_cases ε
  · simpa using gaussianStep_two_mul n
  · simpa using gaussianStep_two_mul_add_one n

/-- Partial sum walk `z_n = ∑_{r < n} u_r` in `ℤ[i]`. -/
def gaussianWalk (n : ℕ) : GaussianInt := ∑ r ∈ Finset.range n, gaussianStep r

/-- Definitional unfolding of `gaussianWalk`. -/
theorem gaussianWalk_def (n : ℕ) : gaussianWalk n = ∑ r ∈ Finset.range n, gaussianStep r := rfl

@[simp, grind =]
theorem gaussianWalk_zero : gaussianWalk 0 = 0 := by
  simp [gaussianWalk_def]

@[simp]
theorem gaussianWalk_succ (n : ℕ) : gaussianWalk (n + 1) = gaussianWalk n + gaussianStep n := by
  simp [gaussianWalk_def, Finset.sum_range_succ]

private theorem gaussianStep_pair_sum (r : ℕ) :
    gaussianStep (2 * r) + gaussianStep (2 * r + 1) = ⟨1, 1⟩ * star (gaussianStep r) := by
  rw [gaussianStep_two_mul, gaussianStep_two_mul_add_one]
  calc
    star (gaussianStep r) + ⟨0, 1⟩ * star (gaussianStep r)
        = (1 + ⟨0, 1⟩) * star (gaussianStep r) := by ring
    _ = ⟨1, 1⟩ * star (gaussianStep r) := by rfl

/-- Even-index walk identity `z_{2n} = (1 + i) * \overline{z_n}`. -/
theorem gaussianWalk_two_mul (n : ℕ) :
    gaussianWalk (2 * n) = ⟨1, 1⟩ * star (gaussianWalk n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, gaussianWalk_succ, gaussianWalk_succ, ih,
      add_assoc, gaussianStep_pair_sum, gaussianWalk_succ, star_add, mul_add]

/-- Dyadic walk identity: for `ε < 2`,
`z_{2n+ε} = (1 + i) * \overline{z_n} + ε * \overline{u_n}`. -/
theorem gaussianWalk_dyadic {ε : ℕ} (hε : ε < 2) (n : ℕ) :
    gaussianWalk (2 * n + ε) =
      ⟨1, 1⟩ * star (gaussianWalk n) + (if ε = 0 then 0 else 1) * star (gaussianStep n) := by
  interval_cases ε
  · simp [gaussianWalk_two_mul]
  · rw [gaussianWalk_succ, gaussianWalk_two_mul, gaussianStep_two_mul]
    simp

/-! ### Lemma 4: Gaussian Chord $2$-Adic Valuation -/

private theorem sum_emod_two_of_forall_emod_two_eq_one {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ x ∈ s, f x % 2 = 1) : (∑ x ∈ s, f x) % 2 = (s.card : ℤ) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Int.add_emod,
      hf a (Finset.mem_insert_self a s),
      ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)), Nat.cast_add, Nat.cast_one]
    omega

private theorem gaussianChord_aux :
    ∀ d m n : ℕ, n - m = d → m < n → sigma6 m = sigma6 n →
      gaussianWalk n ≠ gaussianWalk m ∧
      padicValInt 2 (gaussianWalk n - gaussianWalk m).norm = padicValNat 2 (n - m) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro m n hd hmn hσ
    have h2 : Fact (Nat.Prime 2) := ⟨by decide⟩
    let u := m / 2
    let r := m % 2
    let v := n / 2
    let s := n % 2
    have hr : r < 2 := Nat.mod_lt m (by decide)
    have hs : s < 2 := Nat.mod_lt n (by decide)
    have hm : m = 2 * u + r := (Nat.div_add_mod m 2).symm
    have hn : n = 2 * v + s := (Nat.div_add_mod n 2).symm
    by_cases hrs : r = s
    · have huv : u < v := by omega
      have hdiff_lt : v - u < d := by omega
      have hσ_uv : sigma6 u = sigma6 v := by
        interval_cases r
        · have hm0 : m = 2 * u := by omega
          have hn0 : n = 2 * v := by omega
          have hσ' : sigma6 (2 * u) = sigma6 (2 * v) := by simpa [← hm0, ← hn0] using hσ
          rw [sigma6_two_mul, sigma6_two_mul] at hσ'
          exact neg_inj.mp hσ'
        · have hm1 : m = 2 * u + 1 := by omega
          have hn1 : n = 2 * v + 1 := by omega
          have hσ' : sigma6 (2 * u + 1) = sigma6 (2 * v + 1) := by simpa [← hm1, ← hn1] using hσ
          rw [sigma6_two_mul_add_one, sigma6_two_mul_add_one] at hσ'
          exact sub_right_inj.mp hσ'
      have hstep_uv : gaussianStep u = gaussianStep v := by
        rw [gaussianStep_def, hσ_uv, ← gaussianStep_def]
      obtain ⟨hne_uv, hval_uv⟩ := ih (v - u) hdiff_lt u v rfl huv hσ_uv
      have hdiff_z : gaussianWalk n - gaussianWalk m =
          ⟨1, 1⟩ * star (gaussianWalk v - gaussianWalk u) := by
        rw [hn, gaussianWalk_dyadic hs v, hm, gaussianWalk_dyadic hr u, ← hrs, hstep_uv, star_sub]
        ring
      have hnorm_uv_ne : (gaussianWalk v - gaussianWalk u).norm ≠ 0 := by
        intro h0
        apply hne_uv
        exact sub_eq_zero.mp (GaussianInt.norm_eq_zero.mp h0)
      have hnorm_eq : (gaussianWalk n - gaussianWalk m).norm =
          2 * (gaussianWalk v - gaussianWalk u).norm := by
        rw [hdiff_z, Zsqrtd.norm_mul, Zsqrtd.norm_conj]
        have h11 : (⟨1, 1⟩ : GaussianInt).norm = 2 := by decide
        rw [h11]
      have hne_nm : gaussianWalk n ≠ gaussianWalk m := by
        intro heq
        have h0 : (gaussianWalk n - gaussianWalk m).norm = 0 := by simp [heq]
        rw [hnorm_eq] at h0
        omega
      refine ⟨hne_nm, ?_⟩
      rw [hnorm_eq, padicValInt.mul (by decide) hnorm_uv_ne, hval_uv]
      have h2_val : padicValInt 2 (2 : ℤ) = 1 := by
        simpa using (padicValInt_self (p := 2))
      have hnm_eq : n - m = 2 * (v - u) := by omega
      have hvu_ne : v - u ≠ 0 := by omega
      rw [h2_val, hnm_eq, Nat.padicValNat_def, Nat.padicValNat_def,
        multiplicity_base_mul (by decide : 1 < 2) hvu_ne, add_comm]
    · have hsum_ico : gaussianWalk n - gaussianWalk m =
          ∑ k ∈ Finset.Ico m n, gaussianStep k := by
        rw [gaussianWalk_def, gaussianWalk_def, Finset.sum_Ico_eq_sub _ hmn.le]
      have hodd_len : ((n - m : ℕ) : ℤ) % 2 = 1 := by omega
      have hre_im_mod : ((gaussianWalk n - gaussianWalk m).re +
          (gaussianWalk n - gaussianWalk m).im) % 2 = 1 := by
        rw [hsum_ico]
        have hre : (∑ k ∈ Finset.Ico m n, gaussianStep k).re =
            ∑ k ∈ Finset.Ico m n, (gaussianStep k).re := by
          induction (Finset.Ico m n) using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
        have him : (∑ k ∈ Finset.Ico m n, gaussianStep k).im =
            ∑ k ∈ Finset.Ico m n, (gaussianStep k).im := by
          induction (Finset.Ico m n) using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
        rw [hre, him, ← Finset.sum_add_distrib]
        have hmod := sum_emod_two_of_forall_emod_two_eq_one (Finset.Ico m n)
          (fun k ↦ (gaussianStep k).re + (gaussianStep k).im)
          (fun k _ ↦ gaussianUnitPow_re_add_im_emod_two (sigma6 k))
        rw [Nat.card_Ico] at hmod
        exact hmod.trans hodd_len
      have hnorm_mod : (gaussianWalk n - gaussianWalk m).norm % 2 = 1 := by
        let x := (gaussianWalk n - gaussianWalk m).re
        let y := (gaussianWalk n - gaussianWalk m).im
        have hnorm_id : (gaussianWalk n - gaussianWalk m).norm =
            (x + y) * (x + y) + 2 * (-(x * y)) := by
          change x * x - (-1) * y * y = (x + y) * (x + y) + 2 * (-(x * y))
          ring
        rw [hnorm_id, Int.add_mul_emod_self_left, Int.mul_emod, hre_im_mod]
        decide
      have hndvd_z : ¬ (2 : ℤ) ∣ (gaussianWalk n - gaussianWalk m).norm := by
        rw [Int.dvd_iff_emod_eq_zero, hnorm_mod]
        decide
      have hne_nm : gaussianWalk n ≠ gaussianWalk m := by
        intro heq
        apply hndvd_z
        simp [heq]
      have hndvd_nat : ¬ 2 ∣ (n - m) := by omega
      refine ⟨hne_nm, ?_⟩
      rw [padicValInt.eq_zero_of_not_dvd hndvd_z, Nat.padicValNat_def,
        multiplicity_eq_zero_of_not_dvd hndvd_nat]

/-- Non-vanishing of Gaussian chords: if `m < n` and `sigma6 m = sigma6 n`, then
`gaussianWalk n ≠ gaussianWalk m`. -/
theorem gaussianWalk_ne_of_sigma6_eq {m n : ℕ} (hmn : m < n) (hσ : sigma6 m = sigma6 n) :
    gaussianWalk n ≠ gaussianWalk m :=
  (gaussianChord_aux (n - m) m n rfl hmn hσ).1

/-- Integer $2$-adic valuation of Gaussian chord norms: if `m < n` and `sigma6 m = sigma6 n`,
then `padicValInt 2 (gaussianWalk n - gaussianWalk m).norm = padicValNat 2 (n - m)`. -/
theorem padicValInt_norm_gaussianWalk_sub {m n : ℕ} (hmn : m < n) (hσ : sigma6 m = sigma6 n) :
    padicValInt 2 (gaussianWalk n - gaussianWalk m).norm = padicValNat 2 (n - m) :=
  (gaussianChord_aux (n - m) m n rfl hmn hσ).2

/-- Natural $2$-adic valuation of Gaussian chord norms: if `m < n` and `sigma6 m = sigma6 n`,
then `padicValNat 2 (gaussianWalk n - gaussianWalk m).norm.natAbs = padicValNat 2 (n - m)`. -/
theorem padicValNat_norm_gaussianWalk_sub {m n : ℕ} (hmn : m < n) (hσ : sigma6 m = sigma6 n) :
    padicValNat 2 (gaussianWalk n - gaussianWalk m).norm.natAbs = padicValNat 2 (n - m) := by
  rw [Nat.padicValNat_def, ← padicValInt]
  exact padicValInt_norm_gaussianWalk_sub hmn hσ

/-! ### Auxiliary Walk and Dimension-6 Construction -/

/-- State increment sequence `δ_n = σ_{n+1} - σ_n ∈ ZMod 4`. -/
def delta6 (n : ℕ) : ZMod 4 := sigma6 (n + 1) - sigma6 n

/-- Definitional unfolding of `delta6`. -/
theorem delta6_def (n : ℕ) : delta6 n = sigma6 (n + 1) - sigma6 n := rfl

/-- Even-index increment `δ_{2n} = 1` for all `n : ℕ`. -/
@[simp, grind =]
theorem delta6_two_mul (n : ℕ) : delta6 (2 * n) = 1 := by
  rw [delta6_def, sigma6_two_mul_add_one, sigma6_two_mul]
  ring

/-- Odd-index increment `δ_{2n+1} = -1 - δ_n` for all `n : ℕ`. -/
theorem delta6_two_mul_add_one (n : ℕ) : delta6 (2 * n + 1) = -1 - delta6 n := by
  rw [delta6_def, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, sigma6_two_mul,
    sigma6_two_mul_add_one, delta6_def]
  ring

/-- Every increment `delta6 n` lies in `{1, 2} ⊆ ZMod 4`. -/
theorem delta6_eq_one_or_two (n : ℕ) : delta6 n = 1 ∨ delta6 n = 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact Or.inl (delta6_two_mul k)
    · have hk : k < 2 * k + 1 := by omega
      rw [delta6_two_mul_add_one]
      rcases ih k hk with hk1 | hk2
      · right; rw [hk1]; decide
      · left; rw [hk2]; decide

/-- Vertex offsets `d_r` placing the four states of `ZMod 4` at the vertices of the unit square
`[0, 1]^2` (`0 ↦ 0`, `1 ↦ 1`, `2 ↦ i`, `3 ↦ 1 + i`). -/
def dOffset (r : ZMod 4) : GaussianInt :=
  match r.val with
  | 0 => 0
  | 1 => 1
  | 2 => ⟨0, 1⟩
  | _ => ⟨1, 1⟩

/-- Definitional unfolding of `dOffset`. -/
theorem dOffset_def (r : ZMod 4) :
    dOffset r =
      match r.val with
      | 0 => 0
      | 1 => 1
      | 2 => ⟨0, 1⟩
      | _ => ⟨1, 1⟩ := rfl

@[simp, grind =]
theorem dOffset_zero : dOffset 0 = 0 := rfl

@[simp, grind =]
theorem dOffset_one : dOffset 1 = 1 := rfl

@[simp, grind =]
theorem dOffset_two : dOffset 2 = ⟨0, 1⟩ := rfl

@[simp, grind =]
theorem dOffset_three : dOffset 3 = ⟨1, 1⟩ := rfl

/-- Gaussian correction offsets `c_r` (`0 ↦ 0`, `1 ↦ 0`, `2 ↦ 0`, `3 ↦ 1 - i`). -/
def cOffset (r : ZMod 4) : GaussianInt :=
  match r.val with
  | 3 => ⟨1, -1⟩
  | _ => 0

/-- Definitional unfolding of `cOffset`. -/
theorem cOffset_def (r : ZMod 4) :
    cOffset r =
      match r.val with
      | 3 => ⟨1, -1⟩
      | _ => 0 := rfl

@[simp, grind =]
theorem cOffset_zero : cOffset 0 = 0 := rfl

@[simp, grind =]
theorem cOffset_one : cOffset 1 = 0 := rfl

@[simp, grind =]
theorem cOffset_two : cOffset 2 = 0 := rfl

@[simp, grind =]
theorem cOffset_three : cOffset 3 = ⟨1, -1⟩ := rfl

/-- The $5$-dimensional auxiliary walk `R_n = (d_{σ_n}, z_n + c_{σ_n}, n)` in `ℝ^5`. -/
noncomputable def auxPoint6 (n : ℕ) : Fin 5 → ℝ :=
  ![((dOffset (sigma6 n)).re : ℝ), ((dOffset (sigma6 n)).im : ℝ),
    ((gaussianWalk n + cOffset (sigma6 n)).re : ℝ),
    ((gaussianWalk n + cOffset (sigma6 n)).im : ℝ), (n : ℝ)]

/-- Definitional unfolding of `auxPoint6`. -/
theorem auxPoint6_def (n : ℕ) :
    auxPoint6 n =
      ![((dOffset (sigma6 n)).re : ℝ), ((dOffset (sigma6 n)).im : ℝ),
        ((gaussianWalk n + cOffset (sigma6 n)).re : ℝ),
        ((gaussianWalk n + cOffset (sigma6 n)).im : ℝ), (n : ℝ)] := rfl

@[simp]
theorem auxPoint6_apply_zero (n : ℕ) : auxPoint6 n 0 = ((dOffset (sigma6 n)).re : ℝ) := rfl

@[simp]
theorem auxPoint6_apply_one (n : ℕ) : auxPoint6 n 1 = ((dOffset (sigma6 n)).im : ℝ) := rfl

@[simp]
theorem auxPoint6_apply_two (n : ℕ) :
    auxPoint6 n 2 = ((gaussianWalk n + cOffset (sigma6 n)).re : ℝ) := rfl

@[simp]
theorem auxPoint6_apply_three (n : ℕ) :
    auxPoint6 n 3 = ((gaussianWalk n + cOffset (sigma6 n)).im : ℝ) := rfl

@[simp]
theorem auxPoint6_apply_four (n : ℕ) : auxPoint6 n 4 = (n : ℝ) := rfl

/-- The auxiliary walk starts at the origin `auxPoint6 0 = 0`. -/
@[simp]
theorem auxPoint6_zero : auxPoint6 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- `auxPoint6` is injective since its fifth coordinate is `n`. -/
theorem auxPoint6_injective : Function.Injective auxPoint6 := by
  intro m n hmn
  have h4 := congrFun hmn 4
  simp only [auxPoint6_apply_four, Nat.cast_inj] at h4
  exact h4

private lemma dOffset_re_zero_or_one (r : ZMod 4) :
    (dOffset r).re = 0 ∨ (dOffset r).re = 1 := by
  fin_cases r <;> decide

private lemma dOffset_im_zero_or_one (r : ZMod 4) :
    (dOffset r).im = 0 ∨ (dOffset r).im = 1 := by
  fin_cases r <;> decide

private lemma eq_of_dOffset_re_im_eq : ∀ {r s : ZMod 4},
    (dOffset r).re = (dOffset s).re → (dOffset r).im = (dOffset s).im → r = s := by
  decide

private lemma strictConvex_zero_one_eq {x₀ x₁ x₂ : ℤ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx₀ : x₀ = 0 ∨ x₀ = 1) (hx₁ : x₁ = 0 ∨ x₁ = 1) (hx₂ : x₂ = 0 ∨ x₂ = 1)
    (hcomb : (p + q) * (x₁ : ℝ) = q * (x₀ : ℝ) + p * (x₂ : ℝ)) :
    x₀ = x₁ ∧ x₁ = x₂ := by
  rcases hx₀ with rfl | rfl <;> rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;>
    simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, zero_add, add_zero] at hcomb <;>
    first | exact ⟨rfl, rfl⟩ | linarith

private lemma padicValNat_two_add_ne_of_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : padicValNat 2 p = padicValNat 2 q) :
    padicValNat 2 (p + q) ≠ padicValNat 2 p := by
  have h2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  set k := padicValNat 2 p
  have hpk : padicValNat 2 p = k := rfl
  have hqk : padicValNat 2 q = k := hpq.symm
  have hdvd_p : 2 ^ k ∣ p := by
    rw [Nat.padicValNat_def] at hpk
    rw [← hpk]
    exact pow_multiplicity_dvd 2 p
  have hdvd_q : 2 ^ k ∣ q := by
    rw [Nat.padicValNat_def] at hqk
    rw [← hqk]
    exact pow_multiplicity_dvd 2 q
  have hndvd_p : ¬ 2 ^ (k + 1) ∣ p := by
    rw [Nat.padicValNat_def] at hpk
    rw [← hpk]
    exact pow_succ_multiplicity_not_dvd hp.ne'
  have hndvd_q : ¬ 2 ^ (k + 1) ∣ q := by
    rw [Nat.padicValNat_def] at hqk
    rw [← hqk]
    exact pow_succ_multiplicity_not_dvd hq.ne'
  obtain ⟨a, ha⟩ := hdvd_p
  obtain ⟨b, hb⟩ := hdvd_q
  have ha_odd : a % 2 = 1 := by
    by_contra h
    have ha2 : 2 ∣ a := by omega
    obtain ⟨a', ha'⟩ := ha2
    apply hndvd_p
    refine ⟨a', ?_⟩
    rw [ha, ha', pow_succ]
    ring
  have hb_odd : b % 2 = 1 := by
    by_contra h
    have hb2 : 2 ∣ b := by omega
    obtain ⟨b', hb'⟩ := hb2
    apply hndvd_q
    refine ⟨b', ?_⟩
    rw [hb, hb', pow_succ]
    ring
  have hab_even : 2 ∣ a + b := by omega
  obtain ⟨c, hc⟩ := hab_even
  have hdvd_sum : 2 ^ (k + 1) ∣ p + q := by
    refine ⟨c, ?_⟩
    calc
      p + q = 2 ^ k * a + 2 ^ k * b := by rw [ha, hb]
      _ = 2 ^ k * (a + b) := by ring
      _ = 2 ^ k * (2 * c) := by rw [hc]
      _ = 2 ^ (k + 1) * c := by rw [pow_succ]; ring
  have hk_le : k + 1 ≤ padicValNat 2 (p + q) := by
    rw [Nat.padicValNat_def, ← multiplicity_dvd_iff_le (by omega : p + q ≠ 0)]
    exact hdvd_sum
  omega

private lemma auxPoint6_collinear_scales {f : Fin 3 → ℕ} (hf : StrictMono f)
    (hcol : Collinear ℝ (Set.range (auxPoint6 ∘ f))) :
    (∀ i : Fin 5, (((f 1 - f 0) + (f 2 - f 1) : ℕ) : ℝ) * (auxPoint6 (f 1) i - auxPoint6 (f 0) i) =
      ((f 1 - f 0 : ℕ) : ℝ) * (auxPoint6 (f 2) i - auxPoint6 (f 0) i)) ∧
    (∀ i : Fin 5, ((f 2 - f 1 : ℕ) : ℝ) * (auxPoint6 (f 1) i - auxPoint6 (f 0) i) =
      ((f 1 - f 0 : ℕ) : ℝ) * (auxPoint6 (f 2) i - auxPoint6 (f 1) i)) := by
  rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3))] at hcol
  obtain ⟨v, hv⟩ := hcol
  choose r hr using fun j : Fin 3 ↦ hv (auxPoint6 (f j)) (Set.mem_range_self j)
  have hab : f 0 < f 1 := hf (by decide : (0 : Fin 3) < 1)
  have hbc : f 1 < f 2 := hf (by decide : (1 : Fin 3) < 2)
  have hac : f 0 < f 2 := hab.trans hbc
  have hpq_eq : f 2 - f 0 = (f 1 - f 0) + (f 2 - f 1) := by omega
  have hcoord : ∀ j : Fin 3, ∀ i : Fin 5,
      auxPoint6 (f j) i - auxPoint6 (f 0) i = (r j - r 0) * v i := by
    intro j i
    have hj := congrFun (hr j) i
    have h0 := congrFun (hr 0) i
    simp only [Function.comp_apply, vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      at hj h0
    linarith
  have hv4_b : (r 1 - r 0) * v 4 = ((f 1 - f 0 : ℕ) : ℝ) := by
    have h := hcoord 1 4
    simp only [auxPoint6_apply_four] at h
    have hcast : ((f 1 : ℝ) - (f 0 : ℝ)) = ((f 1 - f 0 : ℕ) : ℝ) := by
      exact_mod_cast (Int.ofNat_sub hab.le).symm
    linarith
  have hv4_c : (r 2 - r 0) * v 4 = (((f 1 - f 0) + (f 2 - f 1) : ℕ) : ℝ) := by
    have h := hcoord 2 4
    simp only [auxPoint6_apply_four] at h
    have hcast : ((f 2 : ℝ) - (f 0 : ℝ)) = (((f 1 - f 0) + (f 2 - f 1) : ℕ) : ℝ) := by
      rw [← hpq_eq]
      exact_mod_cast (Int.ofNat_sub hac.le).symm
    linarith
  have hv4_bc : (r 2 - r 1) * v 4 = ((f 2 - f 1 : ℕ) : ℝ) := by
    push_cast at hv4_c
    linarith
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hcoord 1 i, hcoord 2 i]
    calc
      (((f 1 - f 0) + (f 2 - f 1) : ℕ) : ℝ) * ((r 1 - r 0) * v i)
          = (r 1 - r 0) * ((((f 1 - f 0) + (f 2 - f 1) : ℕ) : ℝ) * v i) := by ring
      _ = (r 1 - r 0) * ((r 2 - r 0) * v 4 * v i) := by rw [hv4_c]
      _ = ((r 1 - r 0) * v 4) * ((r 2 - r 0) * v i) := by ring
      _ = ((f 1 - f 0 : ℕ) : ℝ) * ((r 2 - r 0) * v i) := by rw [hv4_b]
  · have hcb : auxPoint6 (f 2) i - auxPoint6 (f 1) i =
        (auxPoint6 (f 2) i - auxPoint6 (f 0) i) - (auxPoint6 (f 1) i - auxPoint6 (f 0) i) := by
      ring
    rw [hcb, hcoord 1 i, hcoord 2 i]
    calc
      ((f 2 - f 1 : ℕ) : ℝ) * ((r 1 - r 0) * v i)
          = (r 1 - r 0) * (((f 2 - f 1 : ℕ) : ℝ) * v i) := by ring
      _ = (r 1 - r 0) * ((r 2 - r 1) * v 4 * v i) := by rw [hv4_bc]
      _ = ((r 1 - r 0) * v 4) * ((r 2 - r 0) * v i - (r 1 - r 0) * v i) := by ring
      _ = ((f 1 - f 0 : ℕ) : ℝ) * ((r 2 - r 0) * v i - (r 1 - r 0) * v i) := by rw [hv4_b]

private lemma auxPoint6_sigma6_eq_of_scale {a b c p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hscale : ∀ i : Fin 5,
      ((p + q : ℕ) : ℝ) * (auxPoint6 b i - auxPoint6 a i) =
        (p : ℝ) * (auxPoint6 c i - auxPoint6 a i)) :
    sigma6 a = sigma6 b ∧ sigma6 b = sigma6 c := by
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_real : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hcomb0 : ((p : ℝ) + (q : ℝ)) * ((dOffset (sigma6 b)).re : ℝ) =
      (q : ℝ) * ((dOffset (sigma6 a)).re : ℝ) + (p : ℝ) * ((dOffset (sigma6 c)).re : ℝ) := by
    have h0 := hscale 0
    simp only [auxPoint6_apply_zero, Nat.cast_add] at h0
    linarith
  have hcomb1 : ((p : ℝ) + (q : ℝ)) * ((dOffset (sigma6 b)).im : ℝ) =
      (q : ℝ) * ((dOffset (sigma6 a)).im : ℝ) + (p : ℝ) * ((dOffset (sigma6 c)).im : ℝ) := by
    have h1 := hscale 1
    simp only [auxPoint6_apply_one, Nat.cast_add] at h1
    linarith
  obtain ⟨hre_ab, hre_bc⟩ := strictConvex_zero_one_eq hp_real hq_real
    (dOffset_re_zero_or_one (sigma6 a)) (dOffset_re_zero_or_one (sigma6 b))
    (dOffset_re_zero_or_one (sigma6 c)) hcomb0
  obtain ⟨him_ab, him_bc⟩ := strictConvex_zero_one_eq hp_real hq_real
    (dOffset_im_zero_or_one (sigma6 a)) (dOffset_im_zero_or_one (sigma6 b))
    (dOffset_im_zero_or_one (sigma6 c)) hcomb1
  exact ⟨eq_of_dOffset_re_im_eq hre_ab him_ab, eq_of_dOffset_re_im_eq hre_bc him_bc⟩

private lemma gaussianWalk_norm_scale_of_auxPoint6 {u₁ v₁ u₂ v₂ k₁ k₂ : ℕ}
    (hσ₁ : sigma6 u₁ = sigma6 v₁) (hσ₂ : sigma6 u₂ = sigma6 v₂)
    (h2 : (k₁ : ℝ) * (auxPoint6 v₁ 2 - auxPoint6 u₁ 2) =
      (k₂ : ℝ) * (auxPoint6 v₂ 2 - auxPoint6 u₂ 2))
    (h3 : (k₁ : ℝ) * (auxPoint6 v₁ 3 - auxPoint6 u₁ 3) =
      (k₂ : ℝ) * (auxPoint6 v₂ 3 - auxPoint6 u₂ 3)) :
    (k₁ : ℤ) ^ 2 * (gaussianWalk v₁ - gaussianWalk u₁).norm =
      (k₂ : ℤ) ^ 2 * (gaussianWalk v₂ - gaussianWalk u₂).norm := by
  have hre : (k₁ : ℤ) * (gaussianWalk v₁ - gaussianWalk u₁).re =
      (k₂ : ℤ) * (gaussianWalk v₂ - gaussianWalk u₂).re := by
    simp only [auxPoint6_apply_two, hσ₁, hσ₂, Zsqrtd.re_add, Int.cast_add] at h2
    have h2' : (k₁ : ℝ) * (((gaussianWalk v₁ - gaussianWalk u₁).re : ℤ) : ℝ) =
        (k₂ : ℝ) * (((gaussianWalk v₂ - gaussianWalk u₂).re : ℤ) : ℝ) := by
      simp only [Zsqrtd.re_sub, Int.cast_sub]
      linarith
    exact Int.cast_injective (α := ℝ) (by exact_mod_cast h2')
  have him : (k₁ : ℤ) * (gaussianWalk v₁ - gaussianWalk u₁).im =
      (k₂ : ℤ) * (gaussianWalk v₂ - gaussianWalk u₂).im := by
    simp only [auxPoint6_apply_three, hσ₁, hσ₂, Zsqrtd.im_add, Int.cast_add] at h3
    have h3' : (k₁ : ℝ) * (((gaussianWalk v₁ - gaussianWalk u₁).im : ℤ) : ℝ) =
        (k₂ : ℝ) * (((gaussianWalk v₂ - gaussianWalk u₂).im : ℤ) : ℝ) := by
      simp only [Zsqrtd.im_sub, Int.cast_sub]
      linarith
    exact Int.cast_injective (α := ℝ) (by exact_mod_cast h3')
  simp only [Zsqrtd.norm_def, neg_mul, one_mul, sub_neg_eq_add]
  linear_combination (k₁ : ℤ) * (gaussianWalk v₁ - gaussianWalk u₁).re * hre +
    (k₂ : ℤ) * (gaussianWalk v₂ - gaussianWalk u₂).re * hre +
    (k₁ : ℤ) * (gaussianWalk v₁ - gaussianWalk u₁).im * him +
    (k₂ : ℤ) * (gaussianWalk v₂ - gaussianWalk u₂).im * him

private lemma padicValNat_eq_of_norm_scale {u₁ v₁ u₂ v₂ k₁ k₂ : ℕ}
    (hk₁ : k₁ = v₂ - u₂) (hk₂ : k₂ = v₁ - u₁) (huv₁ : u₁ < v₁) (huv₂ : u₂ < v₂)
    (hσ₁ : sigma6 u₁ = sigma6 v₁) (hσ₂ : sigma6 u₂ = sigma6 v₂)
    (hnorm : (k₁ : ℤ) ^ 2 * (gaussianWalk v₁ - gaussianWalk u₁).norm =
      (k₂ : ℤ) ^ 2 * (gaussianWalk v₂ - gaussianWalk u₂).norm) :
    padicValNat 2 k₁ = padicValNat 2 k₂ := by
  have h2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hne₁ : (gaussianWalk v₁ - gaussianWalk u₁).norm ≠ 0 := fun h0 ↦
    gaussianWalk_ne_of_sigma6_eq huv₁ hσ₁ (sub_eq_zero.mp (GaussianInt.norm_eq_zero.mp h0))
  have hne₂ : (gaussianWalk v₂ - gaussianWalk u₂).norm ≠ 0 := fun h0 ↦
    gaussianWalk_ne_of_sigma6_eq huv₂ hσ₂ (sub_eq_zero.mp (GaussianInt.norm_eq_zero.mp h0))
  have hk₁_ne : k₁ ≠ 0 := by omega
  have hk₂_ne : k₂ ≠ 0 := by omega
  have hmul := congrArg (padicValInt 2) hnorm
  rw [padicValInt.mul (pow_ne_zero 2 (by exact_mod_cast hk₁_ne)) hne₁,
    padicValInt.mul (pow_ne_zero 2 (by exact_mod_cast hk₂_ne)) hne₂,
    padicValInt_norm_gaussianWalk_sub huv₁ hσ₁,
    padicValInt_norm_gaussianWalk_sub huv₂ hσ₂, ← hk₁, ← hk₂] at hmul
  have hpow₁ : padicValInt 2 ((k₁ : ℤ) ^ 2) = 2 * padicValNat 2 k₁ := by
    rw [← Int.natCast_pow, padicValInt.of_nat, Nat.multiplicity_pow, ← Nat.padicValNat_def]
  have hpow₂ : padicValInt 2 ((k₂ : ℤ) ^ 2) = 2 * padicValNat 2 k₂ := by
    rw [← Int.natCast_pow, padicValInt.of_nat, Nat.multiplicity_pow, ← Nat.padicValNat_def]
  rw [hpow₁, hpow₂] at hmul
  change 2 * padicValNat 2 k₁ + padicValNat 2 k₂ =
    2 * padicValNat 2 k₂ + padicValNat 2 k₁ at hmul
  omega

/-- No three points of the auxiliary walk `auxPoint6` are collinear in `ℝ^5`. -/
theorem auxPoint6_no_three_collinear : AvoidsCollinearPoints 3 auxPoint6 := by
  refine (avoidsCollinearPointsOn_iff_forall_strictMono auxPoint6_injective).mpr ?_
  intro f hf hcol
  have hab : f 0 < f 1 := hf (by decide : (0 : Fin 3) < 1)
  have hbc : f 1 < f 2 := hf (by decide : (1 : Fin 3) < 2)
  have hac : f 0 < f 2 := hab.trans hbc
  have hp_pos : 0 < f 1 - f 0 := Nat.sub_pos_of_lt hab
  have hq_pos : 0 < f 2 - f 1 := Nat.sub_pos_of_lt hbc
  obtain ⟨hscale_ab_ac, hscale_ab_bc⟩ := auxPoint6_collinear_scales hf hcol
  obtain ⟨hσ_ab, hσ_bc⟩ := auxPoint6_sigma6_eq_of_scale hp_pos hq_pos hscale_ab_ac
  have hσ_ac : sigma6 (f 0) = sigma6 (f 2) := hσ_ab.trans hσ_bc
  have hnorm_ac := gaussianWalk_norm_scale_of_auxPoint6 hσ_ab hσ_ac
    (hscale_ab_ac 2) (hscale_ab_ac 3)
  have hnorm_bc := gaussianWalk_norm_scale_of_auxPoint6 hσ_ab hσ_bc
    (hscale_ab_bc 2) (hscale_ab_bc 3)
  have hval_ac : padicValNat 2 ((f 1 - f 0) + (f 2 - f 1)) = padicValNat 2 (f 1 - f 0) :=
    padicValNat_eq_of_norm_scale (by omega) rfl hab hac hσ_ab hσ_ac hnorm_ac
  have hval_bc : padicValNat 2 (f 1 - f 0) = padicValNat 2 (f 2 - f 1) :=
    (padicValNat_eq_of_norm_scale rfl rfl hab hbc hσ_ab hσ_bc hnorm_bc).symm
  exact padicValNat_two_add_ne_of_eq hp_pos hq_pos hval_bc hval_ac

/-- Step index assigned to an ordered state transition `(r, s)`:
`(0,1)↦0`, `(1,2)↦1`, `(2,3)↦2`, `(3,0)↦3`, `(0,2)∨(1,3)↦4`, `(2,0)∨(3,1)↦5`. -/
def stepPair6 (r s : ZMod 4) : Fin 6 :=
  if s - r = 1 then
    match r.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | _ => 3
  else
    match r.val with
    | 0 => 4
    | 1 => 4
    | _ => 5

/-- Definitional unfolding of `stepPair6`. -/
theorem stepPair6_def (r s : ZMod 4) :
    stepPair6 r s =
      if s - r = 1 then
        match r.val with
        | 0 => 0
        | 1 => 1
        | 2 => 2
        | _ => 3
      else
        match r.val with
        | 0 => 4
        | 1 => 4
        | _ => 5 := rfl

/-- The dimension-6 step sequence `step6 n : Fin 6` classifying `(sigma6 n, sigma6 (n + 1))`. -/
def step6 (n : ℕ) : Fin 6 := stepPair6 (sigma6 n) (sigma6 (n + 1))

/-- Definitional unfolding of `step6`. -/
theorem step6_def (n : ℕ) : step6 n = stepPair6 (sigma6 n) (sigma6 (n + 1)) := rfl

/-- The infinite standard-basis walk in `ℕ^6` traced by `step6`. -/
def walk6 : ℕ → (Fin 6 → ℕ) := infBasisWalkPoints step6

/-- Definitional unfolding of `walk6`. -/
theorem walk6_def : walk6 = infBasisWalkPoints step6 := rfl

/-- `walk6` is an infinite standard-basis walk in `ℕ^6`. -/
theorem isStdBasisWalk_walk6 : IsStdBasisWalk 6 walk6 :=
  isStdBasisWalk_infBasisWalkPoints step6

/-- The six increment vectors `v₁, ..., v₆ ∈ ℝ^5` corresponding to the collapsed steps of
`auxPoint6`. -/
noncomputable def stepVec6 : Fin 6 → (Fin 5 → ℝ)
  | 0 => ![1, 0, 1, 0, 1]
  | 1 => ![-1, 1, 0, 1, 1]
  | 2 => ![1, 0, 0, -1, 1]
  | 3 => ![-1, -1, -1, 0, 1]
  | 4 => ![0, 1, 1, 0, 1]
  | 5 => ![0, -1, -1, 0, 1]

/-- Definitional values of `stepVec6` on `0, ..., 5`. -/
theorem stepVec6_def (j : Fin 6) :
    stepVec6 j =
      match j with
      | 0 => ![1, 0, 1, 0, 1]
      | 1 => ![-1, 1, 0, 1, 1]
      | 2 => ![1, 0, 0, -1, 1]
      | 3 => ![-1, -1, -1, 0, 1]
      | 4 => ![0, 1, 1, 0, 1]
      | 5 => ![0, -1, -1, 0, 1] := by
  fin_cases j <;> rfl

/-- Linear map `T : ℝ^6 →ₗ[ℝ] ℝ^5` sending standard basis vector `e_j` to `v_{j+1}`. -/
noncomputable def linearMap6 : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun x := ∑ j : Fin 6, x j • stepVec6 j
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Definitional evaluation formula for `linearMap6`. -/
theorem linearMap6_def (x : Fin 6 → ℝ) : linearMap6 x = ∑ j : Fin 6, x j • stepVec6 j := rfl

/-- `linearMap6` sends the `j`-th standard basis vector in `ℝ^6` to `stepVec6 j`. -/
@[simp]
theorem linearMap6_toRealVec_stdBasis (j : Fin 6) :
    linearMap6 (toRealVec (stdBasis 6 j)) = stepVec6 j := by
  rw [linearMap6_def]
  have hsum : ∑ i : Fin 6, toRealVec (stdBasis 6 j) i • stepVec6 i =
      ∑ i : Fin 6, if i = j then stepVec6 j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toRealVec_apply, stdBasis_apply]
    split_ifs with hij
    · subst hij; simp
    · simp
  rw [hsum]
  simp

private def stepVec6Int : Fin 6 → (Fin 5 → ℤ)
  | 0 => ![1, 0, 1, 0, 1]
  | 1 => ![-1, 1, 0, 1, 1]
  | 2 => ![1, 0, 0, -1, 1]
  | 3 => ![-1, -1, -1, 0, 1]
  | 4 => ![0, 1, 1, 0, 1]
  | 5 => ![0, -1, -1, 0, 1]

private lemma stepVec6_eq_intCast (j : Fin 6) (i : Fin 5) :
    stepVec6 j i = (stepVec6Int j i : ℝ) := by
  fin_cases j <;> fin_cases i <;> norm_num [stepVec6, stepVec6Int]

private lemma shadow_step_int_cases : ∀ (r s : ZMod 4), s - r = 1 ∨ s - r = 2 →
    (dOffset s).re - (dOffset r).re = stepVec6Int (stepPair6 r s) 0 ∧
    (dOffset s).im - (dOffset r).im = stepVec6Int (stepPair6 r s) 1 ∧
    (gaussianUnitPow r + cOffset s - cOffset r).re = stepVec6Int (stepPair6 r s) 2 ∧
    (gaussianUnitPow r + cOffset s - cOffset r).im = stepVec6Int (stepPair6 r s) 3 ∧
    1 = stepVec6Int (stepPair6 r s) 4 := by
  decide

private lemma auxPoint6_succ (n : ℕ) :
    auxPoint6 (n + 1) = auxPoint6 n + stepVec6 (step6 n) := by
  have h := shadow_step_int_cases (sigma6 n) (sigma6 (n + 1)) (delta6_eq_one_or_two n)
  rw [← step6_def] at h
  ext i
  rw [Pi.add_apply, stepVec6_eq_intCast]
  fin_cases i
  · change ((dOffset (sigma6 (n + 1))).re : ℝ) =
        ((dOffset (sigma6 n)).re : ℝ) + (stepVec6Int (step6 n) 0 : ℝ)
    exact_mod_cast eq_add_of_sub_eq' h.1
  · change ((dOffset (sigma6 (n + 1))).im : ℝ) =
        ((dOffset (sigma6 n)).im : ℝ) + (stepVec6Int (step6 n) 1 : ℝ)
    exact_mod_cast eq_add_of_sub_eq' h.2.1
  · change ((gaussianWalk (n + 1) + cOffset (sigma6 (n + 1))).re : ℝ) =
        ((gaussianWalk n + cOffset (sigma6 n)).re : ℝ) + (stepVec6Int (step6 n) 2 : ℝ)
    rw [gaussianWalk_succ, gaussianStep_def]
    have hre : (gaussianWalk n + gaussianUnitPow (sigma6 n) + cOffset (sigma6 (n + 1))).re =
        (gaussianWalk n + cOffset (sigma6 n)).re + stepVec6Int (step6 n) 2 := by
      simp only [Zsqrtd.re_add, Zsqrtd.re_sub] at h ⊢
      linarith [h.2.2.1]
    exact_mod_cast hre
  · change ((gaussianWalk (n + 1) + cOffset (sigma6 (n + 1))).im : ℝ) =
        ((gaussianWalk n + cOffset (sigma6 n)).im : ℝ) + (stepVec6Int (step6 n) 3 : ℝ)
    rw [gaussianWalk_succ, gaussianStep_def]
    have him : (gaussianWalk n + gaussianUnitPow (sigma6 n) + cOffset (sigma6 (n + 1))).im =
        (gaussianWalk n + cOffset (sigma6 n)).im + stepVec6Int (step6 n) 3 := by
      simp only [Zsqrtd.im_add, Zsqrtd.im_sub] at h ⊢
      linarith [h.2.2.2.1]
    exact_mod_cast him
  · change ((n + 1 : ℕ) : ℝ) = (n : ℝ) + (stepVec6Int (step6 n) 4 : ℝ)
    have h4 : (n + 1 : ℤ) = (n : ℤ) + stepVec6Int (step6 n) 4 := by
      linarith [h.2.2.2.2]
    exact_mod_cast h4

/-- The linear map `linearMap6` projects the `n`-th point of `walk6` onto `auxPoint6 n`. -/
theorem linearMap6_toRealVec_walk6 (n : ℕ) : linearMap6 (toRealVec (walk6 n)) = auxPoint6 n := by
  induction n with
  | zero =>
    rw [walk6_def, infBasisWalkPoints_zero, toRealVec_zero, map_zero, auxPoint6_zero]
  | succ n ih =>
    rw [walk6_def, infBasisWalkPoints_succ, toRealVec_add, map_add, ← walk6_def, ih,
      linearMap6_toRealVec_stdBasis, auxPoint6_succ]

/-- The walk `walk6` in `ℕ^6` avoids three collinear points. -/
theorem walk6_no_three_collinear : AvoidsCollinearPoints 3 (toRealVec ∘ walk6) := by
  refine AvoidsCollinearPointsOn.of_linearMap linearMap6 ?_ ?_
  · have hcomp : linearMap6 ∘ (toRealVec ∘ walk6) = auxPoint6 :=
      funext linearMap6_toRealVec_walk6
    rw [hcomp]
    exact auxPoint6_injective
  · have hcomp : linearMap6 ∘ (toRealVec ∘ walk6) = auxPoint6 :=
      funext linearMap6_toRealVec_walk6
    rw [hcomp]
    exact auxPoint6_no_three_collinear

/-- There exists an infinite standard-basis walk in `ℕ^6` with no three collinear points. -/
theorem exists_walk6_no_three_collinear :
    ∃ P : ℕ → (Fin 6 → ℕ), IsStdBasisWalk 6 P ∧ AvoidsCollinearPoints 3 (toRealVec ∘ P) :=
  ⟨walk6, isStdBasisWalk_walk6, walk6_no_three_collinear⟩

/-! ### Morphic Formulation and Weak Abelian Squarefreeness -/

/-- The `2`-uniform morphism `γ` on `Fin 8`:
`0↦01`, `1↦20`, `2↦34`, `3↦25`, `4↦62`, `5↦03`, `6↦67`, `7↦36`. -/
def gammaMorphism : TauCeti.UniformMorphism 2 (Fin 8) where
  block a d :=
    match a, d with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 2
    | 1, 1 => 0
    | 2, 0 => 3
    | 2, 1 => 4
    | 3, 0 => 2
    | 3, 1 => 5
    | 4, 0 => 6
    | 4, 1 => 2
    | 5, 0 => 0
    | 5, 1 => 3
    | 6, 0 => 6
    | 6, 1 => 7
    | 7, 0 => 3
    | 7, 1 => 6

/-- Definitional unfolding of `gammaMorphism.block`. -/
theorem gammaMorphism_block_def (a : Fin 8) (d : Fin 2) :
    gammaMorphism.block a d =
      match a, d with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 2
      | 1, 1 => 0
      | 2, 0 => 3
      | 2, 1 => 4
      | 3, 0 => 2
      | 3, 1 => 5
      | 4, 0 => 6
      | 4, 1 => 2
      | 5, 0 => 0
      | 5, 1 => 3
      | 6, 0 => 6
      | 6, 1 => 7
      | 7, 0 => 3
      | 7, 1 => 6 := rfl

/-- `gammaMorphism` is prolongable at `0 : Fin 8`. -/
theorem isProlongable_gammaMorphism : gammaMorphism.IsProlongable 0 :=
  (TauCeti.UniformMorphism.isProlongable_iff gammaMorphism 0).mpr rfl

/-- The letter-to-letter coding `τ : Fin 8 → Fin 6`
(`0↦0, 1↦1, 2↦2, 3↦3, 4↦4, 5↦1, 6↦5, 7↦4`). -/
def tau6 : Fin 8 → Fin 6
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 1
  | 6 => 5
  | 7 => 4

/-- Definitional unfolding of `tau6`. -/
theorem tau6_def (a : Fin 8) :
    tau6 a =
      match a with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 3
      | 4 => 4
      | 5 => 1
      | 6 => 5
      | 7 => 4 := rfl

/-- The infinite morphic word `τ(γ^ω(0))` over `Fin 6`. -/
def dim6Word (n : ℕ) : Fin 6 := tau6 (gammaMorphism.fixedPoint 0 n)

/-- Definitional unfolding of `dim6Word`. -/
theorem dim6Word_def (n : ℕ) : dim6Word n = tau6 (gammaMorphism.fixedPoint 0 n) := rfl

/-- State-pair map `π : Fin 8 → ZMod 4 × ZMod 4` identifying each letter of `Fin 8` with a pair
`(σ_n, σ_{n+1})`. -/
def piPair : Fin 8 → ZMod 4 × ZMod 4
  | 0 => (0, 1)
  | 1 => (1, 3)
  | 2 => (3, 0)
  | 3 => (1, 2)
  | 4 => (2, 0)
  | 5 => (0, 2)
  | 6 => (2, 3)
  | 7 => (3, 1)

/-- Definitional unfolding of `piPair`. -/
theorem piPair_def (a : Fin 8) :
    piPair a =
      match a with
      | 0 => (0, 1)
      | 1 => (1, 3)
      | 2 => (3, 0)
      | 3 => (1, 2)
      | 4 => (2, 0)
      | 5 => (0, 2)
      | 6 => (2, 3)
      | 7 => (3, 1) := rfl

private lemma piPair_gammaMorphism_block_zero (a : Fin 8) :
    piPair (gammaMorphism.block a 0) = (-(piPair a).1, 1 - (piPair a).1) := by
  fin_cases a <;> decide

private lemma piPair_gammaMorphism_block_one (a : Fin 8) :
    piPair (gammaMorphism.block a 1) = (1 - (piPair a).1, -(piPair a).2) := by
  fin_cases a <;> decide

/-- At every position `n : ℕ`, `piPair (gammaMorphism.fixedPoint 0 n) = (sigma6 n, sigma6 (n + 1))`.
-/
theorem piPair_gammaMorphism_fixedPoint (n : ℕ) :
    piPair (gammaMorphism.fixedPoint 0 n) = (sigma6 n, sigma6 (n + 1)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [TauCeti.UniformMorphism.fixedPoint_zero, piPair_def]
    · have hk : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have ihk := ih (n / 2) hk
      have h1 : (piPair (gammaMorphism.fixedPoint 0 (n / 2))).1 = sigma6 (n / 2) :=
        congrArg Prod.fst ihk
      have h2 : (piPair (gammaMorphism.fixedPoint 0 (n / 2))).2 = sigma6 (n / 2 + 1) :=
        congrArg Prod.snd ihk
      have hdiv_mod := isProlongable_gammaMorphism.fixedPoint_div_mod (by decide) n
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · have hn_eq : n = 2 * (n / 2) := by omega
        have hd0 : (⟨n % 2, Nat.mod_lt n (by decide)⟩ : Fin 2) = 0 := Fin.ext hmod
        rw [hd0] at hdiv_mod
        rw [hdiv_mod, piPair_gammaMorphism_block_zero, h1]
        conv_rhs => rw [hn_eq, sigma6_two_mul, sigma6_two_mul_add_one]
      · have hn_eq : n = 2 * (n / 2) + 1 := by omega
        have hn1_eq : n + 1 = 2 * (n / 2 + 1) := by omega
        have hd1 : (⟨n % 2, Nat.mod_lt n (by decide)⟩ : Fin 2) = 1 := Fin.ext hmod
        rw [hd1] at hdiv_mod
        rw [hdiv_mod, piPair_gammaMorphism_block_one, h1, h2]
        have hrhs : (sigma6 n, sigma6 (n + 1)) =
            (1 - sigma6 (n / 2), -sigma6 (n / 2 + 1)) := by
          rw [show sigma6 n = sigma6 (2 * (n / 2) + 1) from congrArg sigma6 hn_eq,
            show sigma6 (n + 1) = sigma6 (2 * (n / 2 + 1)) from congrArg sigma6 hn1_eq,
            sigma6_two_mul_add_one, sigma6_two_mul]
        exact hrhs.symm

/-- Coordinate permutation on `Fin 6` identifying `dim6Word` with `step6` (`0↦0`, `1↦4`, `2↦3`,
`3↦1`, `4↦5`, `5↦2`). -/
def perm6 : Equiv.Perm (Fin 6) where
  toFun := ![0, 4, 3, 1, 5, 2]
  invFun := ![0, 3, 5, 2, 1, 4]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

@[simp, grind =]
theorem perm6_zero : perm6 0 = 0 := rfl

@[simp, grind =]
theorem perm6_one : perm6 1 = 4 := rfl

@[simp, grind =]
theorem perm6_two : perm6 2 = 3 := rfl

@[simp, grind =]
theorem perm6_three : perm6 3 = 1 := rfl

@[simp, grind =]
theorem perm6_four : perm6 4 = 5 := rfl

@[simp, grind =]
theorem perm6_five : perm6 5 = 2 := rfl

private lemma perm6_tau6_eq_stepPair6 (a : Fin 8) :
    perm6 (tau6 a) = stepPair6 (piPair a).1 (piPair a).2 := by
  fin_cases a <;> decide

/-- For every `n : ℕ`, `perm6 (dim6Word n) = step6 n`. -/
theorem perm6_dim6Word (n : ℕ) : perm6 (dim6Word n) = step6 n := by
  rw [dim6Word_def, perm6_tau6_eq_stepPair6, piPair_gammaMorphism_fixedPoint, step6_def]

/-- The walk `infBasisWalkPoints dim6Word` in `ℕ^6` avoids three collinear points. -/
theorem dim6Word_walk_no_three_collinear :
    AvoidsCollinearPoints 3 (toRealVec ∘ infBasisWalkPoints dim6Word) := by
  let e : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun x a ↦ x (perm6 a)
      invFun := fun x a ↦ x (perm6.symm a)
      left_inv := fun x ↦ by ext a; simp
      right_inv := fun x ↦ by ext a; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : e ∘ (toRealVec ∘ walk6) = toRealVec ∘ infBasisWalkPoints dim6Word := by
    ext n a
    change toRealVec (walk6 n) (perm6 a) = toRealVec (infBasisWalkPoints dim6Word n) a
    simp only [toRealVec_apply, walk6_def, infBasisWalkPoints_apply]
    have hpref : List.infPrefix step6 n = (List.infPrefix dim6Word n).map perm6 := by
      refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
      rw [List.getElem_infPrefix, List.getElem_map, List.getElem_infPrefix, perm6_dim6Word]
    rw [hpref, List.count_map_of_injective _ _ perm6.injective]
  rw [← hcomp]
  exact (avoidsCollinearPointsOn_linearEquiv_iff e).mpr walk6_no_three_collinear

/-- The infinite word `dim6Word` over `Fin 6` avoids weak abelian squares. -/
theorem dim6Word_avoids_weakAbelianSquares : InfAvoidsWeakAbelianPower 2 dim6Word :=
  (avoidsCollinear_infBasisWalkPoints_iff (by omega) dim6Word).mp dim6Word_walk_no_three_collinear

private lemma gammaMorphism_wordBlock (a : Fin 8) :
    gammaMorphism.wordBlock a = [gammaMorphism.block a 0, gammaMorphism.block a 1] := by
  rw [TauCeti.UniformMorphism.wordBlock_def]
  rfl

/-- The $32$-letter prefix of `dim6Word` matches
`01203401215201203403543401203401`. -/
theorem infPrefix_dim6Word_32 :
    List.infPrefix dim6Word 32 =
      [0, 1, 2, 0, 3, 4, 0, 1, 2, 1, 5, 2, 0, 1, 2, 0,
       3, 4, 0, 3, 5, 4, 3, 4, 0, 1, 2, 0, 3, 4, 0, 1] := by
  have hiter_eq : List.infPrefix (gammaMorphism.fixedPoint 0) 32 = gammaMorphism.iterWord 0 5 := by
    rw [isProlongable_gammaMorphism.iterWord_eq_map_range (by decide) 5, List.infPrefix_def]
    rfl
  have hpref_map : List.infPrefix dim6Word 32 =
      (List.infPrefix (gammaMorphism.fixedPoint 0) 32).map tau6 := by
    simp only [List.infPrefix_def, List.map_map]
    rfl
  rw [hpref_map, hiter_eq]
  simp only [TauCeti.UniformMorphism.iterWord_succ, TauCeti.UniformMorphism.iterWord_zero,
    TauCeti.UniformMorphism.expandWord_cons, TauCeti.UniformMorphism.expandWord_nil,
    gammaMorphism_wordBlock, List.nil_append, List.cons_append]
  decide

end Papers.arxiv_2609_20366
