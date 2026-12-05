module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Oded Lachish, Nikhil
   S. Mande, "Directed Cut-Query Complexity of Finding a King", arXiv:2610.40521 (v1),
   https://arxiv.org/abs/2610.40521. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40521.Structure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Direct Lower Bound and Main Theorem for Directed Cut-Query Complexity of Finding a King

This module formalizes Section 3 (`\label{sec:lower}`) and the main result (`\label{thm:main}`) of
Ziad Ismaili Alaoui, Oded Lachish, and Nikhil S. Mande, *Directed Cut-Query Complexity of Finding a
King* (`arXiv:2610.40521v1`):

1. **Realizing bounded degree perturbations (`main.tex:184-216`)**:
   - `landau_score_criterion` (`\label{thm:landau}`): Landau's characterization of realizable
     nondecreasing tournament score sequences via prefix sums, instantiated from
     `Digraph.exists_isTournament_fin_outDegree_eq_iff_of_monotone`.
   - `realizable_of_middle_bounds` (`\label{lem:middle}`): for $n \ge 4$, every integer vector
     $\mathbf{d} \in \mathbb{Z}^n$ with $n/4 \le d_i \le 3n/4$ and $\sum_{i=1}^n d_i = \binom{n}{2}$
     is the outdegree sequence of an $n$-vertex tournament.
2. **Pigeonhole kernel vector & odd-`n` adversary (`main.tex:218-280`)**:
   - `exists_nonzero_kernel_vec` (`\label{lem:pigeonhole}`): if $M \in \{0,1\}^{k \times n}$ and
     $(R+1)^n > (nR+1)^k$ with $R \ge 1$, there exists a nonzero $z \in \mathbb{Z}^n$ with
     $Mz = 0$ and $|z_i| \le R$.
   - `regularTournamentOdd`, `regularTournamentOdd_isTournament`, `regularTournamentOdd_outDegree`:
     explicit circulant regular tournament on `2m + 1` vertices with uniform outdegree `m`.
   - `ddcKing_odd_lower_bound` (`\label{thm:odd}`): for odd $n \ge 17$,
     $\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) \ge \frac{n}{2} - \frac{3n}{2 \log n} - 1$.
3. **Sink padding & main theorem (`main.tex:282-301`, `main.tex:63-70`)**:
   - `ddcKing_mono_succ` (`\label{lem:padding}`): for every $n \ge 2$,
     $\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) \ge \mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_{n-1})$.
   - `ddcKing_asymptotic_half` (`main.tex:70`): for every $\varepsilon > 0$ and all sufficiently
     large $n$, $\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) \ge (1/2 - \varepsilon) n$.
   - `ddcKing_main` (`\label{thm:main}`): for all sufficiently large $n$,
     $\frac{n}{3} < \mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) \le n - 1$.

## Main declarations

- `Papers.«arxiv-2610.40521».landau_score_criterion`
- `Papers.«arxiv-2610.40521».realizable_of_middle_bounds`
- `Papers.«arxiv-2610.40521».exists_nonzero_kernel_vec`
- `Papers.«arxiv-2610.40521».regularTournamentOdd`
- `Papers.«arxiv-2610.40521».ddcKing_odd_lower_bound`
- `Papers.«arxiv-2610.40521».ddcKing_mono_succ`
- `Papers.«arxiv-2610.40521».ddcKing_asymptotic_half`
- `Papers.«arxiv-2610.40521».ddcKing_main`

## Source correspondence

- `main.tex`:
  - `\label{thm:landau}` (`main.tex:185-192`): `landau_score_criterion`.
  - `\label{lem:middle}` (`main.tex:195-202`): `realizable_of_middle_bounds`.
  - `\label{lem:pigeonhole}` (`main.tex:220-226`): `exists_nonzero_kernel_vec`.
  - `\label{thm:odd}` (`main.tex:232-237`): `ddcKing_odd_lower_bound`.
  - `\label{lem:padding}` (`main.tex:284-286`): `ddcKing_mono_succ`.
  - `main.tex:70`: `ddcKing_asymptotic_half`.
  - `\label{thm:main}` (`main.tex:63-68`): `ddcKing_main`.
-/

public section

open Finset Filter

namespace Papers.arxiv_2610_40521

section LandauAndMiddle

/-- **Landau's theorem (`\label{thm:landau}`)**: a nondecreasing sequence `s : Fin n → ℕ` is the
outdegree sequence of a tournament on `Fin n` if and only if `∑ i, s i = n.choose 2` and every
initial segment of length `k ≤ n` has sum at least `k.choose 2`. -/
theorem landau_score_criterion {n : ℕ} {s : Fin n → ℕ} (hs : Monotone s) :
    IsRealizableOutDegree s ↔
      ∑ i : Fin n, s i = n.choose 2 ∧
        ∀ k : ℕ, k ≤ n →
          k.choose 2 ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), s i := by
  rw [isRealizableOutDegree_iff]
  exact Digraph.exists_isTournament_fin_outDegree_eq_iff_of_monotone hs

/-- Permuting a realizable outdegree vector along `σ : Fin n ≃ Fin n` preserves realizability. -/
private lemma isRealizableOutDegree_comp_equiv {n : ℕ} {s : Fin n → ℕ} (σ : Fin n ≃ Fin n)
    (hs : IsRealizableOutDegree (s ∘ σ)) : IsRealizableOutDegree s := by
  obtain ⟨D_s, hD_s, hdeg_s⟩ := isRealizableOutDegree_iff.mp hs
  let D : Digraph (Fin n) := ⟨fun x y ↦ D_s.Adj (σ.symm x) (σ.symm y)⟩
  let φ : D.Iso D_s :=
    { toEquiv := σ.symm
      map_rel_iff' := Iff.rfl }
  refine isRealizableOutDegree_iff.mpr ⟨D, φ.isTournament_iff.mpr hD_s, fun x ↦ ?_⟩
  classical
  have hdeg_at : D_s.outDegree (σ.symm x) = s x := by
    simpa [Function.comp_apply] using hdeg_s (σ.symm x)
  rw [Digraph.outDegree_eq_card_filter, ← hdeg_at, Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun w _ ↦ σ.symm w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ σ.symm.injective h)
    (fun y hy ↦ ⟨σ y, ?_, σ.symm_apply_apply y⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    change D_s.Adj (σ.symm x) (σ.symm (σ y))
    simpa using hy

/-- **Bounded degree perturbations (`\label{lem:middle}`)**: for `n ≥ 4`, any integer vector
`d : Fin n → ℤ` satisfying `n / 4 ≤ d i ≤ 3 * n / 4` (written as `n ≤ 4 * d i` and
`4 * d i ≤ 3 * n`) and `∑ i, d i = n.choose 2` is realizable as a tournament outdegree vector. -/
theorem realizable_of_middle_bounds {n : ℕ} (hn : 4 ≤ n) {d : Fin n → ℤ}
    (hbound : ∀ i : Fin n, (n : ℤ) ≤ 4 * d i ∧ 4 * d i ≤ 3 * (n : ℤ))
    (hsum : ∑ i : Fin n, d i = ((n.choose 2 : ℕ) : ℤ)) :
    IsRealizableOutDegree (fun i : Fin n ↦ (d i).toNat) := by
  let u : Fin n → ℕ := fun i ↦ (d i).toNat
  have hu_cast : ∀ i : Fin n, ((u i : ℕ) : ℤ) = d i := by
    intro i
    have h0 : 0 ≤ d i := by
      have h1 := (hbound i).1
      omega
    exact Int.toNat_of_nonneg h0
  have hu_bound : ∀ i : Fin n, n ≤ 4 * u i ∧ 4 * u i ≤ 3 * n := by
    intro i
    have hb := hbound i
    have hc := hu_cast i
    omega
  have hu_sum : ∑ i : Fin n, u i = n.choose 2 := by
    zify
    simp_rw [hu_cast]
    exact hsum
  let σ : Fin n ≃ Fin n := Tuple.sort u
  let s : Fin n → ℕ := u ∘ σ
  have hs_mono : Monotone s := Tuple.monotone_sort u
  have hs_sum : ∑ i : Fin n, s i = n.choose 2 := by
    have hcomp : ∑ i : Fin n, s i = ∑ i : Fin n, u (σ i) := rfl
    rw [hcomp, Equiv.sum_comp σ u, hu_sum]
  have hs_bound : ∀ i : Fin n, n ≤ 4 * s i ∧ 4 * s i ≤ 3 * n := fun i ↦ hu_bound (σ i)
  refine isRealizableOutDegree_comp_equiv σ ((landau_score_criterion hs_mono).mpr ⟨hs_sum, ?_⟩)
  intro k hk
  let L := Finset.univ.filter (fun j : Fin n ↦ j.1 < k)
  let R := Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < k)
  have hL_sum_eq : ∑ i ∈ L, s i = ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), s i := rfl
  have hL_card : #L = k := by
    have heq : L = Finset.univ.map ⟨fun i : Fin k ↦ ⟨i.1, i.2.trans_le hk⟩,
        fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext j
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  have hLR_sum : ∑ i ∈ L, s i + ∑ i ∈ R, s i = n.choose 2 := by
    rw [← hs_sum]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < k) s
  have hR_card : #R = n - k := by
    have hcard_split := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun j : Fin n ↦ j.1 < k)
    rw [Finset.card_univ, Fintype.card_fin] at hcard_split
    change #L + #R = n at hcard_split
    omega
  have hchoose_k : 4 * k.choose 2 = 2 * (k * (k - 1)) := by
    rw [Nat.choose_two_right]
    have h2 : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    omega
  have hchoose_n : 4 * n.choose 2 = 2 * (n * (n - 1)) := by
    rw [Nat.choose_two_right]
    have h2 : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    omega
  rw [← hL_sum_eq]
  by_cases hcase : 2 * k ≤ n + 2
  · have hL_ge : k * n ≤ 4 * ∑ i ∈ L, s i := by
      calc
        k * n = ∑ _ ∈ L, n := by rw [Finset.sum_const, hL_card, smul_eq_mul]
        _ ≤ ∑ i ∈ L, 4 * s i := Finset.sum_le_sum fun i _ ↦ (hs_bound i).1
        _ = 4 * ∑ i ∈ L, s i := (Finset.mul_sum L s 4).symm
    have hquad : 2 * (k * (k - 1)) ≤ k * n := by
      cases k with
      | zero => simp
      | succ k' =>
        have h1 : 2 * k' ≤ n := by omega
        calc
          2 * ((k' + 1) * k') = (k' + 1) * (2 * k') := by ring
          _ ≤ (k' + 1) * n := Nat.mul_le_mul_left _ h1
    omega
  · have hR_le : 4 * ∑ i ∈ R, s i ≤ (n - k) * (3 * n) := by
      calc
        4 * ∑ i ∈ R, s i = ∑ i ∈ R, 4 * s i := Finset.mul_sum R s 4
        _ ≤ ∑ _ ∈ R, 3 * n := Finset.sum_le_sum fun i _ ↦ (hs_bound i).2
        _ = (n - k) * (3 * n) := by rw [Finset.sum_const, hR_card, smul_eq_mul]
    have hquad : 2 * (k * (k - 1)) + (n - k) * (3 * n) ≤ 2 * (n * (n - 1)) := by
      have hkn_z : (k : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hk
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub (by omega)
      have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub (by omega)
      have hnk : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hk
      have hcase_z : (n : ℤ) + 3 ≤ 2 * (k : ℤ) := by omega
      have hz : ((2 * (k * (k - 1)) + (n - k) * (3 * n) : ℕ) : ℤ) ≤
          ((2 * (n * (n - 1)) : ℕ) : ℤ) := by
        push_cast [hk1, hn1, hnk]
        nlinarith
      exact Nat.cast_le.mp hz
    omega

end LandauAndMiddle

section PigeonholeAndRegularTournament

/-- **Pigeonhole kernel vector (`\label{lem:pigeonhole}`)**: given a `{0, 1}`-matrix
`M : Fin k → Fin n → ℕ` and `R ≥ 1` with `(R + 1)^n > (n * R + 1)^k`, there exists a nonzero
integer vector `z : Fin n → ℤ` in the kernel of `M` with `|z j| ≤ R` for all `j`. -/
theorem exists_nonzero_kernel_vec {k n R : ℕ} (M : Fin k → Fin n → ℕ)
    (hM : ∀ (i : Fin k) (j : Fin n), M i j ≤ 1) (hpig : (n * R + 1) ^ k < (R + 1) ^ n) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ (∀ i : Fin k, ∑ j : Fin n, (M i j : ℤ) * z j = 0) ∧
      ∀ j : Fin n, |z j| ≤ (R : ℤ) := by
  have hbound_val : ∀ (x : Fin n → Fin (R + 1)) (i : Fin k),
      ∑ j : Fin n, M i j * (x j).1 < n * R + 1 := by
    intro x i
    calc
      ∑ j : Fin n, M i j * (x j).1 ≤ ∑ _ : Fin n, 1 * R := by
        refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul (hM i j) (Nat.le_of_lt_succ (x j).2)
      _ = n * R := by simp
      _ < n * R + 1 := Nat.lt_succ_self _
  let f : (Fin n → Fin (R + 1)) → (Fin k → Fin (n * R + 1)) :=
    fun x i ↦ ⟨∑ j : Fin n, M i j * (x j).1, hbound_val x i⟩
  have hcard : Fintype.card (Fin k → Fin (n * R + 1)) < Fintype.card (Fin n → Fin (R + 1)) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using hpig
  obtain ⟨x, y, hxy_ne, hf_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let z : Fin n → ℤ := fun j ↦ ((x j).1 : ℤ) - ((y j).1 : ℤ)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro hz0
    apply hxy_ne
    ext j
    have hzj : ((x j).1 : ℤ) - ((y j).1 : ℤ) = 0 := congrFun hz0 j
    omega
  · intro i
    have hrow : ∑ j : Fin n, M i j * (x j).1 = ∑ j : Fin n, M i j * (y j).1 :=
      congrArg Fin.val (congrFun hf_eq i)
    have hrow_z : ((∑ j : Fin n, M i j * (x j).1 : ℕ) : ℤ) =
        ((∑ j : Fin n, M i j * (y j).1 : ℕ) : ℤ) := congrArg Nat.cast hrow
    push_cast at hrow_z
    calc
      ∑ j : Fin n, (M i j : ℤ) * z j =
          ∑ j : Fin n, ((M i j : ℤ) * ((x j).1 : ℤ) - (M i j : ℤ) * ((y j).1 : ℤ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [z]
        ring
      _ = (∑ j : Fin n, (M i j : ℤ) * ((x j).1 : ℤ)) -
            (∑ j : Fin n, (M i j : ℤ) * ((y j).1 : ℤ)) :=
        Finset.sum_sub_distrib (f := fun j : Fin n ↦ (M i j : ℤ) * ((x j).1 : ℤ))
          (g := fun j : Fin n ↦ (M i j : ℤ) * ((y j).1 : ℤ))
      _ = 0 := sub_eq_zero.mpr hrow_z
  · intro j
    have hx_le : (x j).1 ≤ R := Nat.le_of_lt_succ (x j).2
    have hy_le : (y j).1 ≤ R := Nat.le_of_lt_succ (y j).2
    dsimp [z]
    rw [abs_le]
    omega

/-- Explicit regular tournament on `Fin (2 * m + 1)` where `i → j` iff
`1 ≤ (j - i) mod (2m + 1) ≤ m`. -/
def regularTournamentOdd (m : ℕ) : Digraph (Fin (2 * m + 1)) where
  Adj i j :=
    0 < (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ∧
      (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ≤ m

/-- `regularTournamentOdd m` is a tournament on `Fin (2 * m + 1)`. -/
theorem regularTournamentOdd_isTournament (m : ℕ) : (regularTournamentOdd m).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp [regularTournamentOdd]
    have h0 : (i.1 + (2 * m + 1) - i.1) % (2 * m + 1) = 0 := by
      have : i.1 + (2 * m + 1) - i.1 = 2 * m + 1 := by omega
      rw [this, Nat.mod_self]
    omega
  · dsimp [regularTournamentOdd]
    have hi_lt : i.1 < 2 * m + 1 := i.2
    have hj_lt : j.1 < 2 * m + 1 := j.2
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have hab : 0 < (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ∧
        (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ≤ 2 * m ∧
        (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) +
          (i.1 + (2 * m + 1) - j.1) % (2 * m + 1) = 2 * m + 1 := by
      by_cases hilt : i.1 < j.1
      · have ha : j.1 + (2 * m + 1) - i.1 = (2 * m + 1) + (j.1 - i.1) := by omega
        have ha_mod : (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) = j.1 - i.1 := by
          rw [ha, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hb_mod : (i.1 + (2 * m + 1) - j.1) % (2 * m + 1) = i.1 + (2 * m + 1) - j.1 := by
          rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · have hjlt : j.1 < i.1 := by omega
        have hb : i.1 + (2 * m + 1) - j.1 = (2 * m + 1) + (i.1 - j.1) := by omega
        have hb_mod : (i.1 + (2 * m + 1) - j.1) % (2 * m + 1) = i.1 - j.1 := by
          rw [hb, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have ha_mod : (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) = j.1 + (2 * m + 1) - i.1 := by
          rw [Nat.mod_eq_of_lt (by omega)]
        omega
    omega

/-- Every vertex of `regularTournamentOdd m` has outdegree `m`. -/
theorem regularTournamentOdd_outDegree (m : ℕ) (i : Fin (2 * m + 1)) :
    (regularTournamentOdd m).outDegree i = m := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hi_lt : i.1 < 2 * m + 1 := i.2
  have hbij : #(Finset.univ.filter fun w : Fin (2 * m + 1) ↦ (regularTournamentOdd m).Adj i w) =
      #(Finset.univ : Finset (Fin m)) := by
    refine Finset.card_bij (fun j hj ↦
        ⟨(j.1 + (2 * m + 1) - i.1) % (2 * m + 1) - 1, by
          rw [Finset.mem_filter] at hj
          dsimp [regularTournamentOdd] at hj
          omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ hval ↦ ?_)
      (fun t _ ↦ ?_)
    · have hj₁_lt : j₁.1 < 2 * m + 1 := j₁.2
      have hj₂_lt : j₂.1 < 2 * m + 1 := j₂.2
      rw [Finset.mem_filter] at hj₁ hj₂
      dsimp [regularTournamentOdd] at hj₁ hj₂
      have hv : (j₁.1 + (2 * m + 1) - i.1) % (2 * m + 1) =
          (j₂.1 + (2 * m + 1) - i.1) % (2 * m + 1) := by
        have h1 := congrArg Fin.val hval
        dsimp at h1
        omega
      have hmod1 : (j₁.1 + (2 * m + 1) - i.1) % (2 * m + 1) =
          if i.1 ≤ j₁.1 then j₁.1 - i.1 else j₁.1 + (2 * m + 1) - i.1 := by
        by_cases hle : i.1 ≤ j₁.1
        · have heq : j₁.1 + (2 * m + 1) - i.1 = (2 * m + 1) + (j₁.1 - i.1) := by omega
          simp only [hle, ↓reduceIte]
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · simp only [hle, ↓reduceIte]
          exact Nat.mod_eq_of_lt (by omega)
      have hmod2 : (j₂.1 + (2 * m + 1) - i.1) % (2 * m + 1) =
          if i.1 ≤ j₂.1 then j₂.1 - i.1 else j₂.1 + (2 * m + 1) - i.1 := by
        by_cases hle : i.1 ≤ j₂.1
        · have heq : j₂.1 + (2 * m + 1) - i.1 = (2 * m + 1) + (j₂.1 - i.1) := by omega
          simp only [hle, ↓reduceIte]
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · simp only [hle, ↓reduceIte]
          exact Nat.mod_eq_of_lt (by omega)
      rw [hmod1, hmod2] at hv
      split_ifs at hv <;> exact Fin.ext (by omega)
    · have ht_lt : t.1 < m := t.2
      let j : Fin (2 * m + 1) := ⟨(i.1 + t.1 + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
      have hdiff : (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) = t.1 + 1 := by
        dsimp [j]
        by_cases hwrap : i.1 + t.1 + 1 < 2 * m + 1
        · rw [Nat.mod_eq_of_lt hwrap]
          have heq : i.1 + t.1 + 1 + (2 * m + 1) - i.1 = (2 * m + 1) + (t.1 + 1) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have hmod : (i.1 + t.1 + 1) % (2 * m + 1) = i.1 + t.1 + 1 - (2 * m + 1) := by
            have heq : i.1 + t.1 + 1 = (2 * m + 1) + (i.1 + t.1 + 1 - (2 * m + 1)) := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have heq2 : i.1 + t.1 + 1 - (2 * m + 1) + (2 * m + 1) - i.1 = t.1 + 1 := by omega
          rw [heq2, Nat.mod_eq_of_lt (by omega)]
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, Fin.ext (by dsimp; omega)⟩
      dsimp [regularTournamentOdd]
      omega
  rw [hbij, Finset.card_fin]

end PigeonholeAndRegularTournament

section OddLowerBound

/-- Numerical log bound for `thm:odd` (`main.tex:271-279`): if `(R + 1)^n ≤ (n * R + 1)^(q + 1)`
with `n ≥ 17` and `R = n / 8`, then `q ≥ n / 2 - 3 * n / (2 * Real.log n) - 1`. -/
private lemma query_lower_of_pigeonhole_bound {n q : ℕ} (hn : 17 ≤ n)
    (hpig : (n / 8 + 1) ^ n ≤ (n * (n / 8) + 1) ^ (q + 1)) :
    (n : ℝ) / 2 - 3 * (n : ℝ) / (2 * Real.log (n : ℝ)) - 1 ≤ (q : ℝ) := by
  set R := n / 8
  have hR_ge : 2 ≤ R := by omega
  have hR_upper : n < 8 * (R + 1) := by omega
  have hR_le_n : R ≤ n := Nat.div_le_self n 8
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
  have hR1_pos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
  have hnR1_pos : (0 : ℝ) < ((n * R + 1 : ℕ) : ℝ) := by positivity
  have hpig_r : ((R + 1 : ℕ) : ℝ) ^ n ≤ ((n * R + 1 : ℕ) : ℝ) ^ (q + 1) := by
    exact_mod_cast hpig
  have hlog_pow : (n : ℝ) * Real.log ((R + 1 : ℕ) : ℝ) ≤
      ((q + 1 : ℕ) : ℝ) * Real.log ((n * R + 1 : ℕ) : ℝ) := by
    have h := Real.log_le_log (pow_pos hR1_pos n) hpig_r
    simpa [Real.log_pow] using h
  have hR1_ge_div8 : (n : ℝ) / 8 ≤ ((R + 1 : ℕ) : ℝ) := by
    have h1 : (n : ℝ) ≤ 8 * ((R + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_of_lt hR_upper)
    linarith
  have hlog8_le_3 : Real.log 8 ≤ 3 := by
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8_le : (8 : ℝ) ≤ Real.exp 3 := by
      calc
        (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := by gcongr
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h8_le
  have hlog_lhs : Real.log (n : ℝ) - 3 ≤ Real.log ((R + 1 : ℕ) : ℝ) := by
    calc
      Real.log (n : ℝ) - 3 ≤ Real.log (n : ℝ) - Real.log 8 := by linarith
      _ = Real.log ((n : ℝ) / 8) := (Real.log_div hn_pos.ne' (by norm_num)).symm
      _ ≤ Real.log ((R + 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) hR1_ge_div8
  have hnR1_le_sq : ((n * R + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnat : n * R + 1 ≤ n * n := by
      have hmul : n * (R + 1) ≤ n * n := Nat.mul_le_mul_left n (by omega : R + 1 ≤ n)
      linarith [show n * (R + 1) = n * R + n by ring]
    have hreal : ((n * R + 1 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [sq] using hreal
  have hlog_rhs : Real.log ((n * R + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    calc
      Real.log ((n * R + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
        Real.log_le_log hnR1_pos hnR1_le_sq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow, Nat.cast_ofNat]
  have hq1_nonneg : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by positivity
  have hcomb : (n : ℝ) * (Real.log (n : ℝ) - 3) ≤ ((q + 1 : ℕ) : ℝ) * (2 * Real.log (n : ℝ)) := by
    calc
      (n : ℝ) * (Real.log (n : ℝ) - 3) ≤ (n : ℝ) * Real.log ((R + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_lhs hn_pos.le
      _ ≤ ((q + 1 : ℕ) : ℝ) * Real.log ((n * R + 1 : ℕ) : ℝ) := hlog_pow
      _ ≤ ((q + 1 : ℕ) : ℝ) * (2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_rhs hq1_nonneg
  have h2log_pos : 0 < 2 * Real.log (n : ℝ) := by positivity
  have hdiv : ((n : ℝ) * (Real.log (n : ℝ) - 3)) / (2 * Real.log (n : ℝ)) ≤ ((q + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ h2log_pos).mpr hcomb
  have hsplit : ((n : ℝ) * (Real.log (n : ℝ) - 3)) / (2 * Real.log (n : ℝ)) =
      (n : ℝ) / 2 - 3 * (n : ℝ) / (2 * Real.log (n : ℝ)) := by
    field_simp [hlog_n_pos.ne']
  rw [hsplit, Nat.cast_add, Nat.cast_one] at hdiv
  linarith

/-- **Odd-`n` lower bound (`\label{thm:odd}`)**: for every odd integer `n ≥ 17`,
$\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) \ge \frac{n}{2} - \frac{3n}{2 \log n} - 1$. -/
theorem ddcKing_odd_lower_bound {n : ℕ} (hn : 17 ≤ n) (hodd : Odd n) :
    (n : ℝ) / 2 - 3 * (n : ℝ) / (2 * Real.log (n : ℝ)) - 1 ≤ (ddcKing n : ℝ) := by
  obtain ⟨m, rfl⟩ := hodd
  set N := 2 * m + 1
  have hN_ge : 17 ≤ N := hn
  have hex : ∃ alg : CutQueryTree (Fin N) (Fin N), SolvesKing N alg := by
    obtain ⟨alg, hsol, _⟩ := exists_solvesKing_queries_le (by omega : 1 ≤ N)
    exact ⟨alg, hsol⟩
  suffices hforall : ∀ alg : CutQueryTree (Fin N) (Fin N), SolvesKing N alg →
      (N : ℝ) / 2 - 3 * (N : ℝ) / (2 * Real.log (N : ℝ)) - 1 ≤ (alg.worstCaseQueries : ℝ) by
    obtain ⟨alg₀, hsol₀⟩ := hex
    have hmem_ne : ({q : ℕ | ∃ alg : CutQueryTree (Fin N) (Fin N),
        SolvesKing N alg ∧ alg.worstCaseQueries ≤ q}).Nonempty :=
      ⟨alg₀.worstCaseQueries, alg₀, hsol₀, le_rfl⟩
    have hle_sInf : ∀ q ∈ {q : ℕ | ∃ alg : CutQueryTree (Fin N) (Fin N),
        SolvesKing N alg ∧ alg.worstCaseQueries ≤ q},
        (N : ℝ) / 2 - 3 * (N : ℝ) / (2 * Real.log (N : ℝ)) - 1 ≤ (q : ℝ) := by
      rintro q ⟨alg, hsol, hq⟩
      exact (hforall alg hsol).trans (Nat.cast_le.mpr hq)
    rw [ddcKing_def]
    by_cases hneg : (N : ℝ) / 2 - 3 * (N : ℝ) / (2 * Real.log (N : ℝ)) - 1 ≤ 0
    · exact hneg.trans (Nat.cast_nonneg _)
    · push Not at hneg
      have hceil_le :
          Nat.ceil ((N : ℝ) / 2 - 3 * (N : ℝ) / (2 * Real.log (N : ℝ)) - 1) ≤
            sInf {q : ℕ | ∃ alg : CutQueryTree (Fin N) (Fin N),
              SolvesKing N alg ∧ alg.worstCaseQueries ≤ q} := by
        refine le_csInf hmem_ne fun q hq ↦ ?_
        exact Nat.ceil_le.mpr (hle_sInf q hq)
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
  intro alg hsol
  let D₀ := regularTournamentOdd m
  have hD₀ : D₀.IsTournament := regularTournamentOdd_isTournament m
  have hD₀_deg : ∀ j : Fin N, D₀.outDegree j = m := regularTournamentOdd_outDegree m
  let tr := alg.trace (cutCount D₀)
  let q := alg.queriesMade (cutCount D₀)
  have hq_len : tr.length = q := (CutQueryTree.queriesMade_def alg (cutCount D₀)).symm
  have hq_le_wc : q ≤ alg.worstCaseQueries := alg.queriesMade_le_worstCaseQueries hD₀
  let v := alg.eval (cutCount D₀)
  set R := N / 8
  suffices hpig_opp : (R + 1) ^ N ≤ (N * R + 1) ^ (q + 1) by
    exact (query_lower_of_pigeonhole_bound hN_ge hpig_opp).trans (Nat.cast_le.mpr hq_le_wc)
  by_contra hlt
  push Not at hlt
  let M : Fin (q + 1) → Fin N → ℕ := fun i j ↦
    if hi : i.1 = 0 then 1
    else if j ∈ tr.get ⟨i.1 - 1, by omega⟩ then 1 else 0
  have hM_le : ∀ (i : Fin (q + 1)) (j : Fin N), M i j ≤ 1 := by
    intro i j
    dsimp [M]
    split_ifs <;> omega
  obtain ⟨z₀, hz₀_ne, hz₀_ker, hz₀_bound⟩ := exists_nonzero_kernel_vec M hM_le hlt
  have hz₀_sum : ∑ j : Fin N, z₀ j = 0 := by
    have h0 := hz₀_ker ⟨0, Nat.zero_lt_succ q⟩
    simpa [M] using h0
  have hz₀_query : ∀ (i : Fin q), ∑ j ∈ tr.get ⟨i.1, by omega⟩, z₀ j = 0 := by
    intro i
    have hpt : (∑ x : Fin N, (M ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ x : ℤ) * z₀ x) =
        ∑ x : Fin N, if x ∈ tr.get ⟨i.1, by omega⟩ then z₀ x else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [M]
      by_cases hx : x ∈ tr.get ⟨i.1, by omega⟩
      · simp
      · simp
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hpt
    exact hpt.symm.trans (hz₀_ker ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
  have hex_ne_v : ∃ w : Fin N, z₀ w ≠ z₀ v := by
    by_contra hall_eq
    push Not at hall_eq
    have hconst : ∑ j : Fin N, z₀ j = (N : ℤ) * z₀ v := by
      calc
        ∑ j : Fin N, z₀ j = ∑ _ : Fin N, z₀ v := Finset.sum_congr rfl fun j _ ↦ hall_eq j
        _ = (N : ℤ) * z₀ v := by simp
    rw [hz₀_sum] at hconst
    have hN_ne : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hzv0 : z₀ v = 0 := (mul_eq_zero.mp hconst.symm).resolve_left hN_ne
    apply hz₀_ne
    ext j
    rw [hall_eq j, hzv0]
    rfl
  obtain ⟨w₀, hw₀_ne⟩ := hex_ne_v
  have hex_signed : ∃ z : Fin N → ℤ,
      (∑ j : Fin N, z j = 0) ∧
      (∀ i : Fin q, ∑ j ∈ tr.get ⟨i.1, by omega⟩, z j = 0) ∧
      (∀ j : Fin N, |z j| ≤ (R : ℤ)) ∧
      ∃ w : Fin N, z v < z w := by
    by_cases hlt_v : z₀ v < z₀ w₀
    · exact ⟨z₀, hz₀_sum, hz₀_query, hz₀_bound, w₀, hlt_v⟩
    · refine ⟨fun j ↦ -z₀ j, ?_, ?_, ?_, w₀, by dsimp; omega⟩
      · simp [Finset.sum_neg_distrib, hz₀_sum]
      · intro i
        rw [Finset.sum_neg_distrib, hz₀_query i, neg_zero]
      · intro j
        simpa [abs_neg] using hz₀_bound j
  obtain ⟨z, hz_sum, hz_query, hz_bound, w, hzw_gt⟩ := hex_signed
  let d_int : Fin N → ℤ := fun j ↦ (m : ℤ) + z j
  have hd_middle : ∀ j : Fin N, (N : ℤ) ≤ 4 * d_int j ∧ 4 * d_int j ≤ 3 * (N : ℤ) := by
    intro j
    have hzj := abs_le.mp (hz_bound j)
    have hR_le : 8 * (R : ℤ) ≤ (N : ℤ) := by exact_mod_cast (by omega : 8 * R ≤ N)
    dsimp [d_int]
    omega
  have hd_sum : ∑ j : Fin N, d_int j = ((N.choose 2 : ℕ) : ℤ) := by
    have hchoose : N.choose 2 = N * m := by
      rw [Nat.choose_two_right]
      have : N - 1 = 2 * m := by omega
      rw [this]
      have : N * (2 * m) = 2 * (N * m) := by ring
      omega
    rw [hchoose]
    calc
      ∑ j : Fin N, ((m : ℤ) + z j) = (∑ _ : Fin N, (m : ℤ)) + ∑ j : Fin N, z j :=
        Finset.sum_add_distrib
      _ = ((N * m : ℕ) : ℤ) + 0 := by simp [hz_sum]
      _ = ((N * m : ℕ) : ℤ) := add_zero _
  let d_nat : Fin N → ℕ := fun j ↦ (d_int j).toNat
  have hd_nat_cast : ∀ j : Fin N, ((d_nat j : ℕ) : ℤ) = (m : ℤ) + z j := by
    intro j
    have h0 : 0 ≤ d_int j := by
      have h1 := (hd_middle j).1
      omega
    exact Int.toNat_of_nonneg h0
  have hd_real : IsRealizableOutDegree d_nat :=
    realizable_of_middle_bounds (by omega : 4 ≤ N) hd_middle hd_sum
  have hd_lt : d_nat v < d_nat w := by
    have hv_c := hd_nat_cast v
    have hw_c := hd_nat_cast w
    omega
  obtain ⟨D', hD', hdeg', hcov⟩ := exists_realization_covers_of_lt hd_real hd_lt
  have hcut_agree : ∀ S ∈ tr, cutCount D' S = cutCount D₀ S := by
    intro S hS
    rw [cutCount_eq_sum_outDegree_sub hD', cutCount_eq_sum_outDegree_sub hD₀]
    congr 1
    obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hS
    rw [← hidx_eq]
    have hsum_z := hz_query ⟨idx.1, by omega⟩
    have hsum_eq : ((∑ j ∈ tr.get idx, D'.outDegree j : ℕ) : ℤ) =
        ((∑ j ∈ tr.get idx, D₀.outDegree j : ℕ) : ℤ) := by
      push_cast
      simp_rw [hdeg', hD₀_deg, hd_nat_cast]
      rw [Finset.sum_add_distrib, hsum_z, add_zero]
    exact_mod_cast hsum_eq
  have heval_eq : alg.eval (cutCount D') = alg.eval (cutCount D₀) := by
    have hgen : ∀ (t : CutQueryTree (Fin N) (Fin N)),
        (∀ S ∈ t.trace (cutCount D₀), cutCount D' S = cutCount D₀ S) →
        t.eval (cutCount D') = t.eval (cutCount D₀) := by
      intro t
      induction t with
      | output _ => intro _; simp
      | query S next ih =>
        intro htr
        simp only [CutQueryTree.trace_query, List.mem_cons, forall_eq_or_imp] at htr
        simp only [CutQueryTree.eval_query, htr.1]
        exact ih (cutCount D₀ S) htr.2
    exact hgen alg hcut_agree
  have hv_king : D'.IsKing v := by
    dsimp [v]
    rw [← heval_eq]
    exact (solvesKing_iff.mp hsol) D' hD'
  exact hcov.not_isKing hD' hv_king

end OddLowerBound

section SinkPaddingAndMain

/-- Restrict a subset `S : Finset (Fin (k + 1))` to `Fin k` along `Fin.castSucc`. -/
private def restrictFinset {k : ℕ} (S : Finset (Fin (k + 1))) : Finset (Fin k) :=
  Finset.univ.filter fun u : Fin k ↦ u.castSucc ∈ S

@[simp] private lemma mem_restrictFinset {k : ℕ} {S : Finset (Fin (k + 1))} {u : Fin k} :
    u ∈ restrictFinset S ↔ u.castSucc ∈ S := by
  simp [restrictFinset]

/-- Extend a digraph `D` on `Fin k` by adjoining `Fin.last k` as a universal sink (`main.tex:288`).
-/
private def extendWithSink {k : ℕ} (D : Digraph (Fin k)) : Digraph (Fin (k + 1)) where
  Adj x y :=
    if hx : x = Fin.last k then False
    else if hy : y = Fin.last k then True
    else D.Adj (x.castPred hx) (y.castPred hy)

private lemma extendWithSink_adj_last_left {k : ℕ} (D : Digraph (Fin k)) (y : Fin (k + 1)) :
    ¬ (extendWithSink D).Adj (Fin.last k) y := by
  simp [extendWithSink]

private lemma extendWithSink_adj_castSucc_last {k : ℕ} (D : Digraph (Fin k)) (u : Fin k) :
    (extendWithSink D).Adj u.castSucc (Fin.last k) := by
  simp [extendWithSink, Fin.castSucc_ne_last]

private lemma extendWithSink_adj_castSucc {k : ℕ} (D : Digraph (Fin k)) (u v : Fin k) :
    (extendWithSink D).Adj u.castSucc v.castSucc ↔ D.Adj u v := by
  simp [extendWithSink, Fin.castSucc_ne_last]

/-- Extending a tournament by a universal sink produces a tournament (`main.tex:288`). -/
private theorem extendWithSink_isTournament {k : ℕ} {D : Digraph (Fin k)} (hD : D.IsTournament) :
    (extendWithSink D).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun u ↦ ?_) x
    · exact extendWithSink_adj_last_left D (Fin.last k)
    · rw [extendWithSink_adj_castSucc]
      exact hD.isLoopless.not_adj_self u
  · revert hxy
    refine Fin.lastCases ?_ (fun u ↦ ?_) x
    · refine Fin.lastCases ?_ (fun v ↦ ?_) y
      · intro hxy; exact absurd rfl hxy
      · intro _; simp [extendWithSink_adj_last_left, extendWithSink_adj_castSucc_last]
    · refine Fin.lastCases ?_ (fun v ↦ ?_) y
      · intro _; simp [extendWithSink_adj_last_left, extendWithSink_adj_castSucc_last]
      · intro hxy
        rw [extendWithSink_adj_castSucc, extendWithSink_adj_castSucc]
        exact hD.adj_iff_not_adj fun huv ↦ hxy (congrArg Fin.castSucc huv)

/-- Directed cut-query formula for `extendWithSink D` (`main.tex:290`). -/
private theorem cutCount_extendWithSink {k : ℕ} (D : Digraph (Fin k)) (S : Finset (Fin (k + 1))) :
    cutCount (extendWithSink D) S =
      cutCount D (restrictFinset S) + if Fin.last k ∈ S then 0 else #(restrictFinset S) := by
  classical
  let A := restrictFinset S
  rw [cutCount_eq_card_filter, cutCount_eq_card_filter]
  let P_all := Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) ↦
    p.1 ∈ S ∧ p.2 ∉ S ∧ (extendWithSink D).Adj p.1 p.2
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := P_all) (p := fun p : Fin (k + 1) × Fin (k + 1) ↦ p.2 = Fin.last k)
  have hlast_card : #(P_all.filter fun p ↦ p.2 = Fin.last k) =
      if Fin.last k ∈ S then 0 else #A := by
    by_cases hlast : Fin.last k ∈ S
    · simp only [hlast, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp
      simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      intro h2
      exact hp.2.1 (h2 ▸ hlast)
    · simp only [hlast, ↓reduceIte]
      refine Finset.card_bij (fun p hp ↦ p.1.castPred (fun h1 ↦ by
          simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact extendWithSink_adj_last_left D p.2 (h1 ▸ hp.1.2.2)))
        (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ hval ↦ ?_)
        (fun u hu ↦ ?_)
      · simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [A, mem_restrictFinset, Fin.castSucc_castPred]
        exact hp.1.1
      · have hp₁ := Finset.mem_filter.mp ‹p₁ ∈ _›
        have hp₂ := Finset.mem_filter.mp ‹p₂ ∈ _›
        have h1 : p₁.1 = p₂.1 := by
          have := congrArg Fin.castSucc hval
          simpa [Fin.castSucc_castPred] using this
        exact Prod.ext h1 (hp₁.2.trans hp₂.2.symm)
      · simp only [A, mem_restrictFinset] at hu
        refine ⟨(u.castSucc, Fin.last k), ?_, by simp⟩
        simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hu, hlast, extendWithSink_adj_castSucc_last D u⟩, trivial⟩
  have hnonlast_card : #(P_all.filter fun p ↦ p.2 ≠ Fin.last k) =
      #{p : Fin k × Fin k | p.1 ∈ A ∧ p.2 ∉ A ∧ D.Adj p.1 p.2} := by
    refine Finset.card_bij (fun p hp ↦
        (p.1.castPred (fun h1 ↦ by
          simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact extendWithSink_adj_last_left D p.2 (h1 ▸ hp.1.2.2)),
         p.2.castPred (Finset.mem_filter.mp hp).2))
      (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ hval ↦ ?_)
      (fun q hq ↦ ?_)
    · simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [A, Finset.mem_filter, Finset.mem_univ, mem_restrictFinset,
        Fin.castSucc_castPred, true_and]
      refine ⟨hp.1.1, hp.1.2.1, ?_⟩
      have hadj := hp.1.2.2
      rw [← Fin.castSucc_castPred p.1, ← Fin.castSucc_castPred p.2,
        extendWithSink_adj_castSucc] at hadj
      exact hadj
    · have h1 : p₁.1 = p₂.1 := by
        have := congrArg Fin.castSucc (Prod.mk.inj hval).1
        simpa [Fin.castSucc_castPred] using this
      have h2 : p₁.2 = p₂.2 := by
        have := congrArg Fin.castSucc (Prod.mk.inj hval).2
        simpa [Fin.castSucc_castPred] using this
      exact Prod.ext h1 h2
    · simp only [A, Finset.mem_filter, Finset.mem_univ, mem_restrictFinset, true_and] at hq
      refine ⟨(q.1.castSucc, q.2.castSucc), ?_, by simp⟩
      simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hq.1, hq.2.1, (extendWithSink_adj_castSucc D q.1 q.2).mpr hq.2.2⟩,
        Fin.castSucc_ne_last q.2⟩
  change #P_all = _
  rw [← hsplit, hlast_card, hnonlast_card]
  dsimp [A]
  omega

/-- Every king of `extendWithSink D` (for `1 ≤ k`) lies in `Fin k` and is a king of `D`
(`main.tex:292`). -/
private theorem isKing_of_extendWithSink {k : ℕ} (hk : 1 ≤ k) {D : Digraph (Fin k)}
    {x : Fin (k + 1)} (hx : (extendWithSink D).IsKing x) :
    ∃ (hx_ne : x ≠ Fin.last k), D.IsKing (x.castPred hx_ne) := by
  have hx_ne : x ≠ Fin.last k := by
    intro hlast
    subst hlast
    let u₀ : Fin k := ⟨0, hk⟩
    rcases hx u₀.castSucc with heq | hadj | ⟨z, hxz, _⟩
    · exact Fin.castSucc_ne_last u₀ heq
    · exact extendWithSink_adj_last_left D u₀.castSucc hadj
    · exact extendWithSink_adj_last_left D z hxz
  refine ⟨hx_ne, fun w ↦ ?_⟩
  rcases hx w.castSucc with heq | hadj | ⟨z, hxz, hzw⟩
  · left
    apply Fin.castSucc_injective
    rw [heq, Fin.castSucc_castPred]
  · right; left
    rw [← Fin.castSucc_castPred x hx_ne, extendWithSink_adj_castSucc] at hadj
    exact hadj
  · right; right
    have hz_ne : z ≠ Fin.last k := fun hlast ↦
      extendWithSink_adj_last_left D w.castSucc (hlast ▸ hzw)
    refine ⟨z.castPred hz_ne, ?_, ?_⟩
    · rw [← Fin.castSucc_castPred x hx_ne, ← Fin.castSucc_castPred z hz_ne,
        extendWithSink_adj_castSucc] at hxz
      exact hxz
    · rw [← Fin.castSucc_castPred z hz_ne, extendWithSink_adj_castSucc] at hzw
      exact hzw

/-- Simulate a `(k + 1)`-vertex cut-query algorithm on a `k`-vertex tournament via sink padding
(`main.tex:288-293`). -/
private def padSimulate {k : ℕ} (u₀ : Fin k) :
    CutQueryTree (Fin (k + 1)) (Fin (k + 1)) → CutQueryTree (Fin k) (Fin k)
  | .output x =>
    if hx : x = Fin.last k then .output u₀ else .output (x.castPred hx)
  | .query S next =>
    let A := restrictFinset S
    .query A fun c ↦ padSimulate u₀ (next (c + if Fin.last k ∈ S then 0 else #A))

private lemma padSimulate_eval_and_queries {k : ℕ} (u₀ : Fin k) (D : Digraph (Fin k))
    (alg : CutQueryTree (Fin (k + 1)) (Fin (k + 1))) :
    (padSimulate u₀ alg).queriesMade (cutCount D) =
      alg.queriesMade (cutCount (extendWithSink D)) ∧
    (padSimulate u₀ alg).eval (cutCount D) =
      let x := alg.eval (cutCount (extendWithSink D))
      if hx : x = Fin.last k then u₀ else x.castPred hx := by
  induction alg with
  | output x =>
    dsimp [padSimulate]
    simp only [CutQueryTree.queriesMade_output, CutQueryTree.eval_output]
    split_ifs <;> simp
  | query S next ih =>
    dsimp [padSimulate]
    simp only [CutQueryTree.queriesMade_query, CutQueryTree.eval_query]
    have hih :=
      ih (cutCount D (restrictFinset S) + if Fin.last k ∈ S then 0 else #(restrictFinset S))
    simpa only [cutCount_extendWithSink D S, Nat.add_right_cancel_iff] using hih

/-- **Sink padding monotonicity (`\label{lem:padding}`)**: for every `n ≥ 2`,
$\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) \ge \mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_{n-1})$. -/
theorem ddcKing_mono_succ {n : ℕ} (hn : 2 ≤ n) : ddcKing (n - 1) ≤ ddcKing n := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one]
    have hk : 1 ≤ k := by omega
    let u₀ : Fin k := ⟨0, hk⟩
    obtain ⟨alg₀, hsol₀, _⟩ := exists_solvesKing_queries_le (by omega : 1 ≤ k + 1)
    have hsim_sol : ∀ alg : CutQueryTree (Fin (k + 1)) (Fin (k + 1)),
        SolvesKing (k + 1) alg → SolvesKing k (padSimulate u₀ alg) := by
      intro alg hsol
      rw [solvesKing_iff] at hsol ⊢
      intro D hD
      rw [(padSimulate_eval_and_queries u₀ D alg).2]
      obtain ⟨hx_ne, hking⟩ :=
        isKing_of_extendWithSink hk (hsol (extendWithSink D) (extendWithSink_isTournament hD))
      simp [hx_ne, hking]
    refine le_ddcKing_of_forall_solvesKing (n := k + 1) (B := ddcKing k) ⟨alg₀, hsol₀⟩ ?_
    intro alg hsol
    refine ddcKing_le_of_solvesKing (hsim_sol alg hsol) ?_
    refine CutQueryTree.worstCaseQueries_le fun D hD ↦ ?_
    rw [(padSimulate_eval_and_queries u₀ D alg).1]
    exact alg.queriesMade_le_worstCaseQueries (extendWithSink_isTournament hD)

/-- **Asymptotic `(1/2 - ε) n` lower bound (`main.tex:70`, `main.tex:296-301`)**: for every
`ε > 0` and all sufficiently large `n`,
$\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) \ge (1/2 - \varepsilon) n$. -/
theorem ddcKing_asymptotic_half {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 - ε) * (n : ℝ) ≤ (ddcKing n : ℝ) := by
  let M : ℕ := max 18 (max (Nat.ceil (3 / ε) + 2) (Nat.ceil (Real.exp (3 / ε)) + 2))
  refine Filter.eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩
  let m : ℕ := if Odd n then n else n - 1
  have hm_odd : Odd m := by
    dsimp [m]
    split_ifs with h
    · exact h
    · rw [Nat.not_odd_iff_even] at h
      obtain ⟨r, rfl⟩ := h
      have hr : 1 ≤ r := by
        have : 18 ≤ r + r := le_trans (le_max_left _ _) hn
        omega
      refine ⟨r - 1, by omega⟩
  have hm_ge_sub1 : n - 1 ≤ m := by
    dsimp [m]
    split_ifs <;> omega
  have hm_le : m ≤ n := by
    dsimp [m]
    split_ifs <;> omega
  have hm_ge17 : 17 ≤ m := by
    have : 18 ≤ n := le_trans (le_max_left _ _) hn
    omega
  have hmono : ddcKing m ≤ ddcKing n := by
    by_cases heq : m = n
    · rw [heq]
    · have hm_eq : m = n - 1 := by omega
      rw [hm_eq]
      exact ddcKing_mono_succ (by omega : 2 ≤ n)
  have hodd_lb := ddcKing_odd_lower_bound hm_ge17 hm_odd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_gt_one : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hlog_m_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt_one
  have h3_div_ε_le_m : 3 / ε ≤ (m : ℝ) := by
    have h1 : Nat.ceil (3 / ε) + 2 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have h2 : Nat.ceil (3 / ε) ≤ m := by omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h2)
  have hexp_le_m : Real.exp (3 / ε) ≤ (m : ℝ) := by
    have h1 : Nat.ceil (Real.exp (3 / ε)) + 2 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have h2 : Nat.ceil (Real.exp (3 / ε)) ≤ m := by omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h2)
  have hlog_ge : 3 / ε ≤ Real.log (m : ℝ) :=
    (Real.le_log_iff_exp_le hm_pos).mpr hexp_le_m
  have hterm1 : 3 * (m : ℝ) / (2 * Real.log (m : ℝ)) ≤ ε / 2 * (n : ℝ) := by
    have hm_le_n : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm_le
    have hprod : 3 ≤ ε * Real.log (m : ℝ) := by
      have := (div_le_iff₀ hε).mp hlog_ge
      linarith
    have h1 : 3 * (m : ℝ) ≤ (ε / 2 * (n : ℝ)) * (2 * Real.log (m : ℝ)) := by
      calc
        3 * (m : ℝ) ≤ (ε * Real.log (m : ℝ)) * (n : ℝ) := by nlinarith
        _ = (ε / 2 * (n : ℝ)) * (2 * Real.log (m : ℝ)) := by ring
    exact (div_le_iff₀ (by positivity)).mpr h1
  have hterm2 : (1 / 2 - ε / 2) * (n : ℝ) ≤ (m : ℝ) / 2 - 1 := by
    have hm_ge_n1 : (n : ℝ) - 1 ≤ (m : ℝ) := by
      have h1 : ((n - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge_sub1
      have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith
    have h3_le_εn : 3 ≤ ε * (n : ℝ) := by
      have hdiv_n : 3 / ε ≤ (n : ℝ) := h3_div_ε_le_m.trans (Nat.cast_le.mpr hm_le)
      have := (div_le_iff₀ hε).mp hdiv_n
      linarith
    linarith
  have hcast_mono : (ddcKing m : ℝ) ≤ (ddcKing n : ℝ) := Nat.cast_le.mpr hmono
  have hcomb : (1 / 2 - ε) * (n : ℝ) ≤
      (m : ℝ) / 2 - 3 * (m : ℝ) / (2 * Real.log (m : ℝ)) - 1 := by
    linarith [hterm1, hterm2]
  exact hcomb.trans (hodd_lb.trans hcast_mono)

/-- **Main theorem (`\label{thm:main}`)**: for all sufficiently large `n`,
$\frac{n}{3} < \mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) \le n - 1$. -/
theorem ddcKing_main :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) / 3 < (ddcKing n : ℝ) ∧ (ddcKing n : ℝ) ≤ (n : ℝ) - 1 := by
  have hhalf := ddcKing_asymptotic_half (ε := 1 / 12) (by norm_num)
  have hpos : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩
  filter_upwards [hhalf, hpos] with n hn_half hn1
  refine ⟨?_, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    linarith
  · have hub := ddcKing_le_sub_one hn1
    have hub_r : ((ddcKing n : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hub
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    linarith

end SinkPaddingAndMain

end Papers.arxiv_2610_40521
