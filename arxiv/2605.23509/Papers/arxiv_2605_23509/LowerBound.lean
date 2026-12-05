module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23509.Defs
public import Papers.arxiv_2605_23509.Ramsey
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomness Lower Bound in the General Label Model (`thm:lb:v2`, `thm:main:v3`)

This module formalizes Section 2.1–2.2 and Theorem `thm:main:v3` of Kumar, Lahiri, and Seshadhri
(`arXiv:2605.23509`):
- `clm:indexv2` (`claim_index_bound`): for `2 ^ r * 2 ^ (q ^ 6) ≤ n` and sufficiently large label
  universe `N`, there is an `n`-element label subset `C ⊆ Fin N` on which all `2 ^ r` canonical
  decision trees become comparison-based and together issue at most `n / q ^ 5` label-query indices.
- `def:chunk` (`IsChunk`), repaired from distance `≥ q` to distance `> 2 * q` so that `B(m)` is
  disjoint from `B(s)` for every seed `s`, together with the counterexample
  `dist_chunk_literal_dist_q_counterexample`.
- `clm:chunk` (`claim_chunk_coverage`): at least `(1 - 1 / q ^ 2) * n` vertices lie in chunks.
- `clm:dist-chunk` (`claim_dist_chunk`): every comparison-based tree in `bT` outputs the same bit
  on all vertices of a chunk.
- `thm:lb:v2` (`theorem_lower_bound_v2`): every `q`-query `r`-bit cut partition oracle cuts at
  least `0.99 * n` vertices with probability `1` on a monotone `C`-labeled `n`-cycle.
- `thm:main:v3` (`theorem_main_lower_bound`): any general-label partition oracle on a family
  containing all cycles (for `0 < ε < 99 / 400`) requires `ω(1)` random bits.
-/

namespace Papers.arxiv_2605_23509

open Finset SimpleGraph

public section

/-! ### 1. Query-Index Bound via Finite Ramsey (`clm:indexv2`) -/

/-- All label-query indices in `Fin n` that step `s : Fin q` of a canonical tree `T` can output on
inputs taking values in `C : Finset (Fin N)`. -/
def CanonicalTree.stepIndices {n N q : ℕ} (T : CanonicalTree n q)
    (C : Finset (Fin N)) (s : Fin q) : Finset (Fin n) := by
  classical
  exact (univ : Finset (Fin (s.1 + 1) → Fin (2 * q + 1) → {x : Fin N // x ∈ C})).image
    fun b => T.nextIdx s (fun r j => (b r j).1.1)

/-- All label-query indices in `Fin n` that a canonical tree `T` can ever issue at any depth
`s : Fin q` on inputs taking values in `C : Finset (Fin N)`. -/
def CanonicalTree.usedIndices {n N q : ℕ} (T : CanonicalTree n q)
    (C : Finset (Fin N)) : Finset (Fin n) := by
  classical
  exact (univ : Finset (Fin q)).biUnion (T.stepIndices C)

/-- Every index actually queried by `T` when run on a `C`-labeled cycle lies in
`T.usedIndices C`. -/
theorem CanonicalTree.queriedIndices_subset_usedIndices {n N q : ℕ} (hn : 0 < n)
    (T : CanonicalTree n q) (C : Finset (Fin N)) (L : Fin n ↪ Fin N)
    (hL : ∀ u, L u ∈ C) (v : Fin n) :
    T.queriedIndices hn L v ⊆ T.usedIndices C := by
  classical
  intro i hi
  rw [CanonicalTree.mem_queriedIndices] at hi
  rcases hi with ⟨s, rfl⟩
  rw [CanonicalTree.usedIndices, mem_biUnion]
  refine ⟨s, mem_univ s, ?_⟩
  rw [CanonicalTree.stepIndices, mem_image]
  let b : Fin (s.1 + 1) → Fin (2 * q + 1) → {x : Fin N // x ∈ C} :=
    fun r j => ⟨cycleBall hn q L (T.seedSeq hn L v s.1 (Nat.le_of_lt s.2) r) j,
      by rw [cycleBall_apply]; exact hL _⟩
  refine ⟨b, mem_univ b, ?_⟩
  congr 1
  funext r j
  rw [CanonicalTree.ballSeq_apply]

/-- Uncurried version of `T.nextIdx s` on `Fin ((s.1 + 1) * (2 * q + 1)) → ℕ`. -/
def CanonicalTree.uncurryNext {n q : ℕ} (T : CanonicalTree n q) (s : Fin q) :
    (Fin ((s.1 + 1) * (2 * q + 1)) → ℕ) → Fin n :=
  fun x => T.nextIdx s (fun r j => x (finProdFinEquiv (r, j)))

/-- Uncurried version of `T.out` on `Fin ((q + 1) * (2 * q + 1)) → ℕ`. -/
def CanonicalTree.uncurryOut {n q : ℕ} (T : CanonicalTree n q) :
    (Fin ((q + 1) * (2 * q + 1)) → ℕ) → Bool :=
  fun x => T.out (fun r j => x (finProdFinEquiv (r, j)))

/-- A canonical tree `T` is *comparison-based on `C`* if all `q` index-selection functions and its
output function are comparison-based on `C.image Fin.val`. -/
@[expose] def CanonicalTree.IsComparisonBasedOn {n N q : ℕ} (C : Finset (Fin N))
    (T : CanonicalTree n q) : Prop :=
  (∀ s : Fin q, Papers.arxiv_2605_23509.IsComparisonBasedOn (↑(C.image Fin.val) : Set ℕ)
    (T.uncurryNext s)) ∧
  Papers.arxiv_2605_23509.IsComparisonBasedOn (↑(C.image Fin.val) : Set ℕ) T.uncurryOut

/-- Elementary arithmetic inequality for `clm:indexv2`: for all `q ≥ 2`,
`q ^ 6 * (q * (2 * q + 1)) ^ (q * (2 * q + 1)) ≤ 2 ^ (q ^ 6)`. -/
private theorem arity_pow_le_two_pow_sixth {q : ℕ} (hq : 2 ≤ q) :
    q ^ 6 * (q * (2 * q + 1)) ^ (q * (2 * q + 1)) ≤ 2 ^ (q ^ 6) := by
  have h3 : ∀ m : ℕ, 2 ≤ m → 3 * m ^ 2 ≤ 2 ^ (m ^ 2) := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
        intro hm
        by_cases hm2 : m = 1
        · subst hm2; norm_num
        · have ih' := ih (by omega)
          have hsq : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
          have hexp : m ^ 2 + 2 ≤ (m + 1) ^ 2 := by nlinarith
          calc
            3 * (m + 1) ^ 2 ≤ 3 * (4 * m ^ 2) := Nat.mul_le_mul_left 3 hsq
            _ = 4 * (3 * m ^ 2) := by ring
            _ ≤ 4 * 2 ^ (m ^ 2) := Nat.mul_le_mul_left 4 ih'
            _ = 2 ^ (m ^ 2 + 2) := by rw [pow_add]; norm_num; ring
            _ ≤ 2 ^ ((m + 1) ^ 2) := Nat.pow_le_pow_right (by omega) hexp
  have h1 : q * (2 * q + 1) ≤ 3 * q ^ 2 := by nlinarith
  have h2 : q * (2 * q + 1) ≤ 2 ^ (q ^ 2) := h1.trans (h3 q hq)
  have hpow1 : (q * (2 * q + 1)) ^ (q * (2 * q + 1)) ≤ 2 ^ (3 * q ^ 4) := by
    calc
      (q * (2 * q + 1)) ^ (q * (2 * q + 1))
          ≤ (2 ^ (q ^ 2)) ^ (q * (2 * q + 1)) := Nat.pow_le_pow_left h2 _
      _ ≤ (2 ^ (q ^ 2)) ^ (3 * q ^ 2) := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) h1
      _ = 2 ^ (q ^ 2 * (3 * q ^ 2)) := (pow_mul 2 _ _).symm
      _ = 2 ^ (3 * q ^ 4) := by congr 1; ring
  have hq6 : q ^ 6 ≤ 2 ^ (q ^ 4) := by
    have hqle : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
    have h6q : 6 * q ≤ q ^ 4 := by
      have hq3 : 8 ≤ q ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
      calc 6 * q ≤ 8 * q := Nat.mul_le_mul_right q (by omega)
        _ ≤ q ^ 3 * q := Nat.mul_le_mul_right q hq3
        _ = q ^ 4 := by ring
    calc
      q ^ 6 ≤ (2 ^ q) ^ 6 := Nat.pow_le_pow_left hqle 6
      _ = 2 ^ (q * 6) := (pow_mul 2 q 6).symm
      _ ≤ 2 ^ (q ^ 4) := Nat.pow_le_pow_right (by omega) (by linarith)
  have h4q4 : q ^ 4 + 3 * q ^ 4 ≤ q ^ 6 := by
    have h4 : 4 ≤ q ^ 2 := by nlinarith
    calc q ^ 4 + 3 * q ^ 4 = 4 * q ^ 4 := by ring
      _ ≤ q ^ 2 * q ^ 4 := Nat.mul_le_mul_right (q ^ 4) h4
      _ = q ^ 6 := by ring
  calc
    q ^ 6 * (q * (2 * q + 1)) ^ (q * (2 * q + 1))
        ≤ 2 ^ (q ^ 4) * 2 ^ (3 * q ^ 4) := Nat.mul_le_mul hq6 hpow1
    _ = 2 ^ (q ^ 4 + 3 * q ^ 4) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (q ^ 6) := Nat.pow_le_pow_right (by omega) h4q4

/-- Cardinality bound on `T.usedIndices C` for a single comparison-based canonical tree. -/
theorem CanonicalTree.card_usedIndices_le {n N q : ℕ} {C : Finset (Fin N)}
    {T : CanonicalTree n q} (hcomp : T.IsComparisonBasedOn C) :
    #(T.usedIndices C) ≤ q * (q * (2 * q + 1)) ^ (q * (2 * q + 1)) := by
  classical
  have hstep : ∀ s : Fin q, #(T.stepIndices C s) ≤ (q * (2 * q + 1)) ^ (q * (2 * q + 1)) := by
    intro s
    let k := (s.1 + 1) * (2 * q + 1)
    let A : Finset (Fin k → ℕ) :=
      (univ : Finset (Fin (s.1 + 1) → Fin (2 * q + 1) → {x : Fin N // x ∈ C})).image
        fun b idx => (b (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).1.1
    have hA : ∀ x ∈ A, ∀ i, x i ∈ (↑(C.image Fin.val) : Set ℕ) := by
      intro x hx i
      rcases mem_image.mp hx with ⟨b, _, rfl⟩
      exact Finset.mem_coe.mpr (mem_image.mpr ⟨_, (b _ _).2, rfl⟩)
    have hsub : T.stepIndices C s ⊆ A.image (T.uncurryNext s) := by
      intro y hy
      rw [CanonicalTree.stepIndices, mem_image] at hy
      rcases hy with ⟨b, hb, rfl⟩
      refine mem_image.mpr ⟨_, mem_image.mpr ⟨b, hb, rfl⟩, ?_⟩
      simp [CanonicalTree.uncurryNext]
    have hle1 : #(T.stepIndices C s) ≤ k ^ k :=
      (Finset.card_le_card hsub).trans (card_image_le_of_isComparisonBasedOn (hcomp.1 s) A hA)
    have hkle : k ≤ q * (2 * q + 1) := Nat.mul_le_mul_right (2 * q + 1) (Nat.succ_le_of_lt s.2)
    have hkpos : 1 ≤ k := Nat.mul_pos (Nat.succ_pos _) (by omega)
    calc
      #(T.stepIndices C s) ≤ k ^ k := hle1
      _ ≤ (q * (2 * q + 1)) ^ k := Nat.pow_le_pow_left hkle k
      _ ≤ (q * (2 * q + 1)) ^ (q * (2 * q + 1)) :=
          Nat.pow_le_pow_right (le_trans hkpos hkle) hkle
  calc
    #(T.usedIndices C) ≤ ∑ s : Fin q, #(T.stepIndices C s) := Finset.card_biUnion_le
    _ ≤ ∑ _s : Fin q, (q * (2 * q + 1)) ^ (q * (2 * q + 1)) :=
        Finset.sum_le_sum fun s _ => hstep s
    _ = q * (q * (2 * q + 1)) ^ (q * (2 * q + 1)) := by simp

/-- **Claim `clm:indexv2` (`main.tex:805-816`)**: for any `n, q, r` with
`2 ^ r * 2 ^ (q ^ 6) ≤ n` (i.e. `r ≤ log₂ n - q ^ 6`), there exists a finite threshold `N₀`
(depending only on `n, q, r`) such that for every `N ≥ N₀` and every `r`-bit randomized `q`-query
canonical oracle `bT : (Fin r → Bool) → CanonicalTree n q`, there exists a subset `C ⊆ Fin N` of
size `n` on which every tree in `bT` is comparison-based and the total number of label-query
indices across all `2 ^ r` trees satisfies `q ^ 5 * #S ≤ n` (i.e. `#S ≤ n / q ^ 5`). -/
theorem claim_index_bound (n q r : ℕ) (hnr : 2 ^ r * 2 ^ (q ^ 6) ≤ n) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ bT : (Fin r → Bool) → CanonicalTree n q,
        ∃ C : Finset (Fin N), C.card = n ∧
          (∀ seed : Fin r → Bool, (bT seed).IsComparisonBasedOn C) ∧
          q ^ 5 * #((univ : Finset (Fin r → Bool)).biUnion fun seed => (bT seed).usedIndices C) ≤
            n := by
  classical
  let eSeed : (Fin r → Bool) ≃ Fin (2 ^ r) :=
    (Fintype.equivFin (Fin r → Bool)).trans (finCongr (by simp))
  let α := 2 ^ r * (q + 1)
  let eIdx : Fin α ≃ Fin (2 ^ r) × Fin (q + 1) := finProdFinEquiv.symm
  let K := (q + 1) * (2 * q + 1)
  let arity : Fin α → ℕ := fun _ => K
  let w := max n 2
  obtain ⟨N₀, hN₀⟩ := theorem_finite_ramsey_comparison α arity w n
  refine ⟨N₀, fun N hNN bT => ?_⟩
  let f : (i : Fin α) → (Fin (arity i) → ℕ) → Fin w := fun i x =>
    let p := eIdx i
    let T := bT (eSeed.symm p.1)
    if hs : p.2.1 < q then
      have hle : (p.2.1 + 1) * (2 * q + 1) ≤ K :=
        Nat.mul_le_mul_right (2 * q + 1) (Nat.succ_le_of_lt p.2.2)
      let val := T.uncurryNext ⟨p.2.1, hs⟩ (fun j => x (Fin.castLE hle j))
      ⟨val.1, lt_of_lt_of_le val.2 (le_max_left n 2)⟩
    else
      let b := T.uncurryOut x
      ⟨if b then 1 else 0, by have : 2 ≤ w := le_max_right n 2; split_ifs <;> omega⟩
  obtain ⟨C₀, hC₀card, hC₀comp, _⟩ := hN₀ f
  let embN : Fin N₀ ↪ Fin N := Fin.castLEEmb hNN
  let C : Finset (Fin N) := C₀.map embN
  have hCimg : (C.image Fin.val) = C₀.image Fin.val := by
    ext a
    simp only [C, mem_image, mem_map]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨Fin.castLE hNN v, ⟨v, hv, rfl⟩, rfl⟩
  have hcomp : ∀ seed : Fin r → Bool, (bT seed).IsComparisonBasedOn C := by
    intro seed
    constructor
    · intro s x y hx hy hord
      let idx : Fin α := eIdx.symm (eSeed seed, s.castSucc)
      have heidx : eIdx idx = (eSeed seed, s.castSucc) := eIdx.apply_symm_apply _
      have hle : (s.1 + 1) * (2 * q + 1) ≤ K :=
        Nat.mul_le_mul_right (2 * q + 1) (Nat.succ_le_of_lt s.castSucc.2)
      have hpos : 0 < (s.1 + 1) * (2 * q + 1) := Nat.mul_pos (Nat.succ_pos _) (by omega)
      let pad : (Fin ((s.1 + 1) * (2 * q + 1)) → ℕ) → (Fin K → ℕ) := fun u j =>
        if h : j.1 < (s.1 + 1) * (2 * q + 1) then u ⟨j.1, h⟩ else u ⟨0, hpos⟩
      have hord_pad : SameOrderType (pad x) (pad y) := by
        intro a b
        dsimp only [pad]
        split_ifs <;> exact hord _ _
      have hcomp_i := hC₀comp idx (pad x) (pad y)
        (fun j => by rw [← hCimg]; dsimp only [pad]; split_ifs <;> exact hx _)
        (fun j => by rw [← hCimg]; dsimp only [pad]; split_ifs <;> exact hy _)
        hord_pad
      have hval := congrArg Fin.val hcomp_i
      have hfun_eq : ∀ u : Fin ((s.1 + 1) * (2 * q + 1)) → ℕ,
          (f idx (pad u)).1 = ((bT seed).uncurryNext s u).1 := by
        intro u
        have hstep : ∀ (p : Fin (2 ^ r) × Fin (q + 1)), p = (eSeed seed, s.castSucc) →
            (if hs : p.2.1 < q then
              have hle' : (p.2.1 + 1) * (2 * q + 1) ≤ K :=
                Nat.mul_le_mul_right (2 * q + 1) (Nat.succ_le_of_lt p.2.2)
              let val := (bT (eSeed.symm p.1)).uncurryNext ⟨p.2.1, hs⟩
                (fun j => pad u (Fin.castLE hle' j))
              (⟨val.1, lt_of_lt_of_le val.2 (le_max_left n 2)⟩ : Fin w)
            else
              let b := (bT (eSeed.symm p.1)).uncurryOut (pad u)
              ⟨if b then 1 else 0, by have : 2 ≤ w := le_max_right n 2; split_ifs <;> omega⟩).1 =
            ((bT seed).uncurryNext s u).1 := by
          rintro _ rfl
          simp only [Equiv.symm_apply_apply, Fin.val_castSucc, s.2, ↓reduceDIte, Fin.eta]
          congr 2
          funext j
          simp [pad, j.2]
        exact hstep (eIdx idx) heidx
      rw [hfun_eq x, hfun_eq y] at hval
      exact Fin.ext hval
    · intro x y hx hy hord
      let idx : Fin α := eIdx.symm (eSeed seed, Fin.last q)
      have heidx : eIdx idx = (eSeed seed, Fin.last q) := eIdx.apply_symm_apply _
      have hcomp_i := hC₀comp idx x y
        (fun j => by rw [← hCimg]; exact hx j)
        (fun j => by rw [← hCimg]; exact hy j)
        hord
      have hval := congrArg Fin.val hcomp_i
      have h1 : (eIdx idx).1 = eSeed seed := congrArg Prod.fst heidx
      have h2 : (eIdx idx).2 = Fin.last q := congrArg Prod.snd heidx
      dsimp only [f] at hval
      simp only [h1, h2, Equiv.symm_apply_apply, Fin.val_last, lt_self_iff_false,
        ↓reduceDIte] at hval
      cases hxout : (bT seed).uncurryOut x <;> cases hyout : (bT seed).uncurryOut y
      · rfl
      · simp [hxout, hyout] at hval
      · simp [hxout, hyout] at hval
      · rfl
  refine ⟨C, by simp [C, hC₀card], hcomp, ?_⟩
  let S := (univ : Finset (Fin r → Bool)).biUnion fun seed => (bT seed).usedIndices C
  by_cases hq0 : q = 0
  · subst hq0; simp
  · by_cases hq1 : q = 1
    · subst hq1
      simpa using Finset.card_le_univ S
    · have hq2 : 2 ≤ q := by omega
      have hScard : #S ≤ 2 ^ r * (q * (q * (2 * q + 1)) ^ (q * (2 * q + 1))) := by
        calc
          #S ≤ ∑ seed : Fin r → Bool, #((bT seed).usedIndices C) := Finset.card_biUnion_le
          _ ≤ ∑ _seed : Fin r → Bool, (q * (q * (2 * q + 1)) ^ (q * (2 * q + 1))) :=
              Finset.sum_le_sum fun seed _ => CanonicalTree.card_usedIndices_le (hcomp seed)
          _ = 2 ^ r * (q * (q * (2 * q + 1)) ^ (q * (2 * q + 1))) := by simp
      calc
        q ^ 5 * #S ≤ q ^ 5 * (2 ^ r * (q * (q * (2 * q + 1)) ^ (q * (2 * q + 1)))) :=
          Nat.mul_le_mul_left _ hScard
        _ = 2 ^ r * (q ^ 6 * (q * (2 * q + 1)) ^ (q * (2 * q + 1))) := by ring
        _ ≤ 2 ^ r * 2 ^ (q ^ 6) := Nat.mul_le_mul_left _ (arity_pow_le_two_pow_sixth hq2)
        _ ≤ n := hnr

/-! ### 2. Cycle Distance, Chunks (`def:chunk`), Coverage (`clm:chunk`) and Indistinguishability -/

/-- Shortest-path distance on `cycleGraph n` between vertices `u, v : Fin n`. -/
def cycleDist (n : ℕ) (u v : Fin n) : ℕ :=
  min ((u.1 + n - v.1) % n) ((v.1 + n - u.1) % n)

theorem cycleDist_comm (n : ℕ) (u v : Fin n) : cycleDist n u v = cycleDist n v u := by
  simp [cycleDist, min_comm]

theorem cycleDist_self {n : ℕ} (u : Fin n) : cycleDist n u u = 0 := by
  simp [cycleDist]

/-- Triangle inequality for `cycleDist`. -/
theorem cycleDist_triangle {n : ℕ} (u v w : Fin n) :
    cycleDist n u w ≤ cycleDist n u v + cycleDist n v w := by
  have hu := u.2; have hv := v.2; have hw := w.2
  have hccw : ∀ a b : Fin n, (a.1 + n - b.1) % n =
      if b.1 ≤ a.1 then a.1 - b.1 else a.1 + n - b.1 := by
    intro a b
    have ha := a.2; have hb := b.2
    by_cases hba : b.1 ≤ a.1
    · simp only [hba, ↓reduceIte]
      have : a.1 + n - b.1 = (a.1 - b.1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [hba, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
  simp only [cycleDist, hccw]
  split_ifs <;> omega

/-- Distance from `v` to `cycleOffset hn q v j` is at most `q` whenever `j ≤ 2 * q` and `q < n`. -/
theorem cycleDist_cycleOffset_le {n : ℕ} (hn : 0 < n) {q : ℕ} (hqn : q < n)
    (v : Fin n) {j : ℕ} (hj : j ≤ 2 * q) :
    cycleDist n v (cycleOffset hn q v j) ≤ q := by
  have hv := v.2
  simp only [cycleDist, cycleOffset_val]
  by_cases hge : q ≤ j
  · have hstep : (v.1 + j + q * n - q) % n = (v.1 + (j - q)) % n := by
      have h1 : v.1 + j + q * n - q = v.1 + (j - q) + q * n := by omega
      rw [h1, Nat.add_mul_mod_self_right]
    rw [hstep]
    refine le_trans (min_le_right _ _) ?_
    by_cases hwrap : v.1 + (j - q) < n
    · rw [Nat.mod_eq_of_lt hwrap]
      have h1 : v.1 + (j - q) + n - v.1 = (j - q) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hmod : (v.1 + (j - q)) % n = v.1 + (j - q) - n := by
        calc (v.1 + (j - q)) % n
            = ((v.1 + (j - q) - n) + n) % n := congrArg (· % n) (by omega)
          _ = (v.1 + (j - q) - n) % n := Nat.add_mod_right _ _
          _ = v.1 + (j - q) - n := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have h1 : v.1 + (j - q) - n + n - v.1 = j - q := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
      omega
  · have hlt : j < q := by omega
    have hstep : (v.1 + j + q * n - q) % n = (v.1 + n - (q - j)) % n := by
      have h1 : v.1 + j + q * n - q = v.1 + n - (q - j) + (q - 1) * n := by
        have : q * n = n + (q - 1) * n := by
          cases q with | zero => omega | succ q' => simp [Nat.succ_mul, add_comm]
        omega
      rw [h1, Nat.add_mul_mod_self_right]
    rw [hstep]
    refine le_trans (min_le_left _ _) ?_
    by_cases hwrap : q - j ≤ v.1
    · have hmod : (v.1 + n - (q - j)) % n = v.1 - (q - j) := by
        calc (v.1 + n - (q - j)) % n
            = ((v.1 - (q - j)) + n) % n := congrArg (· % n) (by omega)
          _ = (v.1 - (q - j)) % n := Nat.add_mod_right _ _
          _ = v.1 - (q - j) := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have h1 : v.1 + n - (v.1 - (q - j)) = (q - j) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hinner : (v.1 + n - (q - j)) % n = v.1 + n - (q - j) := Nat.mod_eq_of_lt (by omega)
      rw [hinner]
      have h1 : v.1 + n - (v.1 + n - (q - j)) = q - j := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Exact value of `cycleOffset` away from the wrap-around boundary. -/
theorem cycleOffset_val_no_wrap {n : ℕ} (hn : 0 < n) (q : ℕ) (v : Fin n) {j : ℕ}
    (hlo : q ≤ v.1) (hhi : v.1 + j < n + q) :
    (cycleOffset hn q v j).1 = v.1 + j - q := by
  rw [cycleOffset_val]
  have h1 : v.1 + j + q * n - q = (v.1 + j - q) + q * n := by omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- The augmented seed set `S ∪ {0, n - 1}` (as in the proof of `clm:chunk`, `main.tex:843`). -/
def augSeeds {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) : Finset (Fin n) :=
  insert ⟨0, hn⟩ (insert ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ S)

/-- A vertex `v : Fin n` is *safe* with respect to seed set `S` and radius `q` if its cycle
distance to every vertex in `S ∪ {0, n - 1}` is strictly greater than `2 * q`. -/
@[expose] def IsSafeVertex {n : ℕ} (hn : 0 < n) (q : ℕ) (S : Finset (Fin n)) (v : Fin n) : Prop :=
  ∀ s ∈ augSeeds hn S, 2 * q < cycleDist n v s

/-- Repaired definition of a *chunk* (`def:chunk`, `main.tex:832-836`): a contiguous interval
`[a, b]` of at least `q ^ 2` vertices (`a + q ^ 2 ≤ b + 1`, `b < n`) every vertex of which is
safe (at cycle distance `> 2 * q` from every vertex in `S ∪ {0, n - 1}`). Under the monotone
labeling of `cycleGraph n`, labels in `[a, b]` are strictly increasing along the interval and
every radius-`q` ball `B(v)` (`v ∈ [a, b]`) is disjoint from every seed ball `B(s)` (`s ∈ S`). -/
structure IsChunk {n : ℕ} (hn : 0 < n) (q : ℕ) (S : Finset (Fin n)) (a b : ℕ) : Prop where
  /-- Valid interval endpoints inside `Fin n`. -/
  end_lt : b < n
  /-- Length at least `q ^ 2`. -/
  len_ge : a + q ^ 2 ≤ b + 1
  /-- Every vertex in `[a, b]` is at cycle distance `> 2 * q` from every augmented seed. -/
  all_safe : ∀ v : Fin n, a ≤ v.1 → v.1 ≤ b → IsSafeVertex hn q S v

/-- **Claim `clm:dist-chunk` (`main.tex:857-873`)**: for any chunk `[a, b]` (with `n ≥ 4 * q + 3`),
any monotone `C`-labeling `L`, and any comparison-based canonical tree `T` whose used indices lie
in `S`, `T` outputs the exact same boolean on all vertices in `[a, b]`. -/
theorem claim_dist_chunk {n N q : ℕ} (hn : 4 * q + 3 ≤ n)
    (C : Finset (Fin N)) (hC : C.card = n) (S : Finset (Fin n))
    (T : CanonicalTree n q) (hcomp : T.IsComparisonBasedOn C)
    (hused : T.usedIndices C ⊆ S)
    {a b : ℕ} (hchunk : IsChunk (by omega : 0 < n) q S a b) :
    let hn0 : 0 < n := by omega
    let L : Fin n ↪ Fin N := (C.orderEmbOfFin hC).toEmbedding
    ∀ u v : Fin n, a ≤ u.1 → u.1 ≤ b → a ≤ v.1 → v.1 ≤ b →
      T.eval hn0 L u = T.eval hn0 L v := by
  intro hn0 L u v hua hub hva hvb
  have hLmem : ∀ w : Fin n, L w ∈ C := fun w => Finset.orderEmbOfFin_mem C hC w
  have hLle : ∀ w₁ w₂ : Fin n, (L w₁).1 ≤ (L w₂).1 ↔ w₁.1 ≤ w₂.1 := fun w₁ w₂ => by
    change (C.orderEmbOfFin hC w₁) ≤ (C.orderEmbOfFin hC w₂) ↔ w₁ ≤ w₂
    exact (C.orderEmbOfFin hC).le_iff_le
  -- Every vertex `w` in `[a, b]` satisfies `2 * q < w.1` and `w.1 + 2 * q + 1 < n`
  have hbounds : ∀ w : Fin n, a ≤ w.1 → w.1 ≤ b → 2 * q < w.1 ∧ w.1 + 2 * q + 1 < n := by
    intro w hwa hwb
    have h0 := hchunk.all_safe w hwa hwb ⟨0, hn0⟩ (mem_insert_self _ _)
    have hlast := hchunk.all_safe w hwa hwb ⟨n - 1, by omega⟩
      (mem_insert_of_mem (mem_insert_self _ _))
    simp only [cycleDist] at h0 hlast
    have hw := w.2
    have h0l : (w.1 + n - 0) % n = w.1 := by
      have : w.1 + n - 0 = w.1 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
    have hlast_r : (n - 1 + n - w.1) % n = n - 1 - w.1 := by
      have : n - 1 + n - w.1 = (n - 1 - w.1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h0l] at h0
    rw [hlast_r] at hlast
    have h1 : 2 * q < w.1 := lt_of_lt_of_le h0 (min_le_left _ _)
    have h2 : 2 * q < n - 1 - w.1 := lt_of_lt_of_le hlast (min_le_right _ _)
    omega
  have ha_lo : 2 * q < a := (hbounds u hua hub).1 |> fun h => by
    have ha_lt : a < n := lt_of_le_of_lt (le_trans hua hub) hchunk.end_lt
    exact (hbounds ⟨a, ha_lt⟩ le_rfl (le_trans hua hub)).1
  have hb_hi : b + 2 * q + 1 < n := (hbounds ⟨b, hchunk.end_lt⟩ (le_trans hua hub) le_rfl).2
  -- Key separation lemma: any point `z` in a radius-`q` ball around a seed `s ∈ S`
  -- lies strictly outside `[a - q, b + q]`.
  have hseed_out : ∀ s ∈ S, ∀ j : Fin (2 * q + 1),
      (cycleOffset hn0 q s j.1).1 < a - q ∨ b + q < (cycleOffset hn0 q s j.1).1 := by
    intro s hs j
    by_contra hmid
    push Not at hmid
    let z := cycleOffset hn0 q s j.1
    have hz1 : a - q ≤ z.1 := hmid.1
    have hz2 : z.1 ≤ b + q := hmid.2
    let wval := min (max z.1 a) b
    have hw_lt : wval < n := lt_of_le_of_lt (min_le_right _ _) hchunk.end_lt
    let w : Fin n := ⟨wval, hw_lt⟩
    have hwa : a ≤ w.1 := le_min (le_max_right z.1 a) (le_trans hua hub)
    have hwb : w.1 ≤ b := min_le_right _ _
    have hzw : cycleDist n z w ≤ q := by
      have hdiff : (z.1 ≤ w.1 ∧ w.1 - z.1 ≤ q) ∨ (w.1 ≤ z.1 ∧ z.1 - w.1 ≤ q) := by
        dsimp only [w, wval]; omega
      simp only [cycleDist]
      rcases hdiff with ⟨hle, hd⟩ | ⟨hle, hd⟩
      · refine le_trans (min_le_right _ _) ?_
        have : w.1 + n - z.1 = (w.1 - z.1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact hd
      · refine le_trans (min_le_left _ _) ?_
        have : z.1 + n - w.1 = (z.1 - w.1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact hd
    have hsz : cycleDist n s z ≤ q :=
      cycleDist_cycleOffset_le hn0 (by omega) s (Nat.le_of_lt_succ j.2)
    have htri : cycleDist n w s ≤ 2 * q := by
      calc cycleDist n w s = cycleDist n s w := cycleDist_comm n w s
        _ ≤ cycleDist n s z + cycleDist n z w := cycleDist_triangle s z w
        _ ≤ q + q := Nat.add_le_add hsz hzw
        _ = 2 * q := by ring
    have hsafe := hchunk.all_safe w hwa hwb s (mem_insert_of_mem (mem_insert_of_mem hs))
    omega
  -- For any `w ∈ [a, b]` and `j : Fin (2*q+1)`, `cycleOffset hn0 q w j.1` has exact value
  -- `w.1 + j.1 - q`, which lies in `[a - q, b + q]`.
  have hchunk_off : ∀ w : Fin n, a ≤ w.1 → w.1 ≤ b → ∀ j : Fin (2 * q + 1),
      (cycleOffset hn0 q w j.1).1 = w.1 + j.1 - q := by
    intro w hwa hwb j
    exact cycleOffset_val_no_wrap hn0 q w (by omega) (by omega)
  -- Induction on step `k ≤ q`: all seeds for `r ≥ 1` agree and belong to `S`, and the collected
  -- ball sequences have the same order type!
  have hind : ∀ (k : ℕ) (hk : k ≤ q),
      (∀ r : Fin (k + 1), 0 < r.1 →
        T.seedSeq hn0 L u k hk r = T.seedSeq hn0 L v k hk r ∧
        T.seedSeq hn0 L u k hk r ∈ S) ∧
      SameOrderType
        (fun idx : Fin ((k + 1) * (2 * q + 1)) =>
          let p := finProdFinEquiv.symm idx
          T.ballSeq hn0 L u k hk p.1 p.2)
        (fun idx : Fin ((k + 1) * (2 * q + 1)) =>
          let p := finProdFinEquiv.symm idx
          T.ballSeq hn0 L v k hk p.1 p.2) := by
    intro k
    induction k with
    | zero =>
        intro hk
        refine ⟨fun r hr => by omega, fun idx₁ idx₂ => ?_⟩
        dsimp only
        rw [CanonicalTree.ballSeq_apply, CanonicalTree.ballSeq_apply,
            CanonicalTree.ballSeq_apply, CanonicalTree.ballSeq_apply]
        have h1 : (finProdFinEquiv.symm idx₁).1 = 0 := Fin.ext (by omega)
        have h2 : (finProdFinEquiv.symm idx₂).1 = 0 := Fin.ext (by omega)
        rw [h1, h2, CanonicalTree.seedSeq_zero, CanonicalTree.seedSeq_zero]
        simp only [cycleBall_apply, hLle, hchunk_off u hua hub, hchunk_off v hva hvb]
        have := (finProdFinEquiv.symm idx₁).2.2
        have := (finProdFinEquiv.symm idx₂).2.2
        omega
    | succ k ih =>
        intro hk
        have hk' : k ≤ q := Nat.le_of_succ_le hk
        obtain ⟨hseed_prev, hord_prev⟩ := ih hk'
        -- Next index chosen at step `k` is identical for `u` and `v`, and lies in `S`
        have hnext_eq : T.nextIdx ⟨k, hk⟩ (T.ballSeq hn0 L u k hk') =
            T.nextIdx ⟨k, hk⟩ (T.ballSeq hn0 L v k hk') := by
          have h1 : T.nextIdx ⟨k, hk⟩ (T.ballSeq hn0 L u k hk') =
              T.uncurryNext ⟨k, hk⟩ (fun idx =>
                let p := finProdFinEquiv.symm idx; T.ballSeq hn0 L u k hk' p.1 p.2) := by
            simp [CanonicalTree.uncurryNext]
          have h2 : T.nextIdx ⟨k, hk⟩ (T.ballSeq hn0 L v k hk') =
              T.uncurryNext ⟨k, hk⟩ (fun idx =>
                let p := finProdFinEquiv.symm idx; T.ballSeq hn0 L v k hk' p.1 p.2) := by
            simp [CanonicalTree.uncurryNext]
          rw [h1, h2]
          exact hcomp.1 ⟨k, hk⟩ _ _
            (fun idx => by
              dsimp only; rw [CanonicalTree.ballSeq_apply, cycleBall_apply]
              exact Finset.mem_coe.mpr (mem_image.mpr ⟨_, hLmem _, rfl⟩))
            (fun idx => by
              dsimp only; rw [CanonicalTree.ballSeq_apply, cycleBall_apply]
              exact Finset.mem_coe.mpr (mem_image.mpr ⟨_, hLmem _, rfl⟩))
            hord_prev
        have hnext_mem : T.nextIdx ⟨k, hk⟩ (T.ballSeq hn0 L u k hk') ∈ S := by
          apply hused
          apply CanonicalTree.queriedIndices_subset_usedIndices hn0 T C L hLmem u
          rw [CanonicalTree.mem_queriedIndices]
          exact ⟨⟨k, hk⟩, rfl⟩
        have hseed_cur : ∀ r : Fin (k + 2), 0 < r.1 →
            T.seedSeq hn0 L u (k + 1) hk r = T.seedSeq hn0 L v (k + 1) hk r ∧
            T.seedSeq hn0 L u (k + 1) hk r ∈ S := by
          intro r
          refine Fin.lastCases ?_ (fun r₀ hr₀ => ?_) r
          · intro _
            rw [CanonicalTree.seedSeq_last, CanonicalTree.seedSeq_last]
            exact ⟨hnext_eq, hnext_mem⟩
          · rw [CanonicalTree.seedSeq_castSucc, CanonicalTree.seedSeq_castSucc]
            exact hseed_prev r₀ hr₀
        have hseed0 : ∀ w : Fin n, T.seedSeq hn0 L w (k + 1) hk 0 = w := by
          intro w
          have hgen : ∀ (m : ℕ) (hm : m ≤ q), T.seedSeq hn0 L w m hm ⟨0, Nat.succ_pos m⟩ = w := by
            intro m
            induction m with
            | zero => intro _; exact CanonicalTree.seedSeq_zero hn0 T L w _
            | succ m ihm =>
                intro hm
                have h0eq : (⟨0, Nat.succ_pos (m + 1)⟩ : Fin (m + 2)) =
                    (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).castSucc := rfl
                rw [h0eq, CanonicalTree.seedSeq_castSucc]
                exact ihm (Nat.le_of_succ_le hm)
          exact hgen (k + 1) hk
        refine ⟨hseed_cur, fun idx₁ idx₂ => ?_⟩
        dsimp only
        set p₁ := finProdFinEquiv.symm idx₁
        set p₂ := finProdFinEquiv.symm idx₂
        rw [CanonicalTree.ballSeq_apply, CanonicalTree.ballSeq_apply,
            CanonicalTree.ballSeq_apply, CanonicalTree.ballSeq_apply]
        simp only [cycleBall_apply, hLle]
        by_cases hp1 : p₁.1.1 = 0 <;> by_cases hp2 : p₂.1.1 = 0
        · have he1 : p₁.1 = 0 := Fin.ext hp1
          have he2 : p₂.1 = 0 := Fin.ext hp2
          rw [he1, he2, hseed0 u, hseed0 v, hchunk_off u hua hub, hchunk_off u hua hub,
              hchunk_off v hva hvb, hchunk_off v hva hvb]
          omega
        · have he1 : p₁.1 = 0 := Fin.ext hp1
          obtain ⟨hs2eq, hs2mem⟩ := hseed_cur p₂.1 (Nat.pos_of_ne_zero hp2)
          rw [he1, hseed0 u, hseed0 v, ← hs2eq, hchunk_off u hua hub, hchunk_off v hva hvb]
          rcases hseed_out _ hs2mem p₂.2 with hlo | hhi
          · have : u.1 + p₁.2.1 - q ≥ a - q := by omega
            have : v.1 + p₁.2.1 - q ≥ a - q := by omega
            constructor <;> intro h <;> omega
          · have : u.1 + p₁.2.1 - q ≤ b + q := by have := p₁.2.2; omega
            have : v.1 + p₁.2.1 - q ≤ b + q := by have := p₁.2.2; omega
            constructor <;> intro h <;> omega
        · have he2 : p₂.1 = 0 := Fin.ext hp2
          obtain ⟨hs1eq, hs1mem⟩ := hseed_cur p₁.1 (Nat.pos_of_ne_zero hp1)
          rw [he2, hseed0 u, hseed0 v, ← hs1eq, hchunk_off u hua hub, hchunk_off v hva hvb]
          rcases hseed_out _ hs1mem p₁.2 with hlo | hhi
          · have : u.1 + p₂.2.1 - q ≥ a - q := by omega
            have : v.1 + p₂.2.1 - q ≥ a - q := by omega
            constructor <;> intro h <;> omega
          · have : u.1 + p₂.2.1 - q ≤ b + q := by have := p₂.2.2; omega
            have : v.1 + p₂.2.1 - q ≤ b + q := by have := p₂.2.2; omega
            constructor <;> intro h <;> omega
        · obtain ⟨hs1eq, _⟩ := hseed_cur p₁.1 (Nat.pos_of_ne_zero hp1)
          obtain ⟨hs2eq, _⟩ := hseed_cur p₂.1 (Nat.pos_of_ne_zero hp2)
          rw [hs1eq, hs2eq]
  -- Apply `T.IsComparisonBasedOn.2` (on `T.out`) at `k = q`
  have hord_q := (hind q le_rfl).2
  rw [CanonicalTree.eval_eq, CanonicalTree.eval_eq]
  have h1 : T.out (T.ballSeq hn0 L u q le_rfl) =
      T.uncurryOut (fun idx =>
        let p := finProdFinEquiv.symm idx; T.ballSeq hn0 L u q le_rfl p.1 p.2) := by
    simp [CanonicalTree.uncurryOut]
  have h2 : T.out (T.ballSeq hn0 L v q le_rfl) =
      T.uncurryOut (fun idx =>
        let p := finProdFinEquiv.symm idx; T.ballSeq hn0 L v q le_rfl p.1 p.2) := by
    simp [CanonicalTree.uncurryOut]
  rw [h1, h2]
  exact hcomp.2 _ _
    (fun idx => by
      dsimp only; rw [CanonicalTree.ballSeq_apply, cycleBall_apply]
      exact Finset.mem_coe.mpr (mem_image.mpr ⟨_, hLmem _, rfl⟩))
    (fun idx => by
      dsimp only; rw [CanonicalTree.ballSeq_apply, cycleBall_apply]
      exact Finset.mem_coe.mpr (mem_image.mpr ⟨_, hLmem _, rfl⟩))
    hord_q

/-- Counterexample to the literal distance-`q` wording in `def:chunk` (`main.tex:832-835`):
for `q = 2`, any `n ≥ 20`, seed `s = 0`, vertices `u = 2` and `v = 3` are both at cycle distance
`≥ 2` from `s = 0`, yet `B(s)` overlaps `B(u)` (both contain `0` and `2`) while `B(s)` and `B(v)`
have different overlap structure, so a comparison-based canonical tree `T` with seed `0`
distinguishes `u` and `v`. -/
theorem dist_chunk_literal_dist_q_counterexample (n : ℕ) (hn : 20 ≤ n) :
    let hn0 : 0 < n := by omega
    ∃ (L : Fin n ↪ Fin n) (S : Finset (Fin n)) (u v : Fin n) (T : CanonicalTree n 2),
      (∀ s ∈ S, 2 ≤ cycleDist n u s) ∧
      (∀ s ∈ S, 2 ≤ cycleDist n v s) ∧
      T.IsComparisonBasedOn (univ : Finset (Fin n)) ∧
      T.usedIndices (univ : Finset (Fin n)) ⊆ S ∧
      T.eval hn0 L u ≠ T.eval hn0 L v := by
  intro hn0
  let z0 : Fin n := ⟨0, hn0⟩
  let L : Fin n ↪ Fin n := Function.Embedding.refl (Fin n)
  let S : Finset (Fin n) := {z0}
  let u : Fin n := ⟨2, by omega⟩
  let v : Fin n := ⟨3, by omega⟩
  let T : CanonicalTree n 2 :=
    { nextIdx := fun _ _ => z0
      out := fun balls => decide (balls 0 0 = balls 1 2) }
  refine ⟨L, S, u, v, T, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs; rw [mem_singleton.mp hs]; simp only [cycleDist, u, z0]
    have h1 : (2 + n - 0) % n = 2 := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (0 + n - 2) % n = n - 2 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; exact le_min le_rfl (by omega)
  · intro s hs; rw [mem_singleton.mp hs]; simp only [cycleDist, v, z0]
    have h1 : (3 + n - 0) % n = 3 := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (0 + n - 3) % n = n - 3 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; exact le_min (by omega) (by omega)
  · refine ⟨fun s x y _ _ _ => rfl, fun x y _ _ hord => ?_⟩
    simp only [CanonicalTree.uncurryOut, T]
    have heq : x (finProdFinEquiv (0, 0)) = x (finProdFinEquiv (1, 2)) ↔
        y (finProdFinEquiv (0, 0)) = y (finProdFinEquiv (1, 2)) := by
      constructor <;> intro h
      · exact le_antisymm ((hord _ _).mp (le_of_eq h)) ((hord _ _).mp (le_of_eq h.symm))
      · exact le_antisymm ((hord _ _).mpr (le_of_eq h)) ((hord _ _).mpr (le_of_eq h.symm))
    simp [heq]
  · intro i hi
    classical
    rw [CanonicalTree.usedIndices, mem_biUnion] at hi
    rcases hi with ⟨s, _, his⟩
    rw [CanonicalTree.stepIndices, mem_image] at his
    rcases his with ⟨_, _, rfl⟩
    simp [T, S]
  · have hseed0 : ∀ w : Fin n, T.seedSeq hn0 L w 2 le_rfl 0 = w := fun w => by
      have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
      have h0' : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
      rw [h0, CanonicalTree.seedSeq_castSucc, h0', CanonicalTree.seedSeq_castSucc,
          CanonicalTree.seedSeq_zero]
    have hseed1 : ∀ w : Fin n, T.seedSeq hn0 L w 2 le_rfl 1 = z0 := fun w => by
      have h1 : (1 : Fin 3) = (Fin.last 1).castSucc := rfl
      rw [h1, CanonicalTree.seedSeq_castSucc, CanonicalTree.seedSeq_last]
    have hu0 : T.ballSeq hn0 L u 2 le_rfl 0 0 = 0 := by
      rw [CanonicalTree.ballSeq_apply, cycleBall_apply, hseed0]
      change (cycleOffset hn0 2 u 0).1 = 0
      rw [cycleOffset_val]
      have h1 : u.1 + 0 + 2 * n - 2 = 2 * n := by dsimp only [u]; omega
      rw [h1, Nat.mul_mod_left]
    have hu1 : T.ballSeq hn0 L u 2 le_rfl 1 2 = 0 := by
      rw [CanonicalTree.ballSeq_apply, cycleBall_apply, hseed1]
      change (cycleOffset hn0 2 z0 2).1 = 0
      rw [cycleOffset_val]
      have h1 : z0.1 + 2 + 2 * n - 2 = 2 * n := by dsimp only [z0]; omega
      rw [h1, Nat.mul_mod_left]
    have hv0 : T.ballSeq hn0 L v 2 le_rfl 0 0 = 1 := by
      rw [CanonicalTree.ballSeq_apply, cycleBall_apply, hseed0]
      change (cycleOffset hn0 2 v 0).1 = 1
      rw [cycleOffset_val]
      have h1 : v.1 + 0 + 2 * n - 2 = 1 + 2 * n := by dsimp only [v]; omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hv1 : T.ballSeq hn0 L v 2 le_rfl 1 2 = 0 := by
      rw [CanonicalTree.ballSeq_apply, cycleBall_apply, hseed1]
      change (cycleOffset hn0 2 z0 2).1 = 0
      rw [cycleOffset_val]
      have h1 : z0.1 + 2 + 2 * n - 2 = 2 * n := by dsimp only [z0]; omega
      rw [h1, Nat.mul_mod_left]
    have hu : T.eval hn0 L u = true := by
      rw [CanonicalTree.eval_eq]
      change decide (T.ballSeq hn0 L u 2 le_rfl 0 0 = T.ballSeq hn0 L u 2 le_rfl 1 2) = true
      rw [hu0, hu1]; rfl
    have hv : T.eval hn0 L v = false := by
      rw [CanonicalTree.eval_eq]
      change decide (T.ballSeq hn0 L v 2 le_rfl 0 0 = T.ballSeq hn0 L v 2 le_rfl 1 2) = false
      rw [hv0, hv1]; rfl
    rw [hu, hv]
    intro hcontra
    cases hcontra

/-- **Claim `clm:chunk` (`main.tex:840-852`)**: for `q ≥ 10`, `n ≥ 8 * q ^ 4`, and any seed set
`S : Finset (Fin n)` with `q ^ 5 * #S ≤ n`, at least `(1 - 1 / q ^ 2) * n` vertices (i.e.
`q ^ 2 * #InChunks ≥ (q ^ 2 - 1) * n`) belong to a chunk `IsChunk hn0 q S a b`. -/
theorem claim_chunk_coverage {n q : ℕ} (hq : 10 ≤ q) (hn : 8 * q ^ 4 ≤ n)
    (S : Finset (Fin n)) (hS : q ^ 5 * #S ≤ n) :
    let hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
    ∃ inChunk : Finset (Fin n),
      (∀ v, v ∈ inChunk ↔ ∃ a b, IsChunk hn0 q S a b ∧ a ≤ v.1 ∧ v.1 ≤ b) ∧
      (q ^ 2 - 1) * n ≤ q ^ 2 * #inChunk := by
  classical
  intro hn0
  let inChunk : Finset (Fin n) :=
    univ.filter fun v => ∃ a b, IsChunk hn0 q S a b ∧ a ≤ v.1 ∧ v.1 ≤ b
  refine ⟨inChunk, fun v => by simp [inChunk], ?_⟩
  have h2q_le_n : 4 * q + 2 < n := by
    have hq4 : q ≤ q ^ 4 := by
      have : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
      calc q = q * 1 := (mul_one q).symm
        _ ≤ q * q ^ 3 := Nat.mul_le_mul_left q this
        _ = q ^ 4 := by ring
    omega
  let Saug := augSeeds hn0 S
  have hSaug_le : #Saug ≤ #S + 2 := by
    calc #Saug ≤ #(insert ⟨n - 1, _⟩ S) + 1 := Finset.card_insert_le _ _
      _ ≤ (#S + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = #S + 2 := by omega
  let Bad : Finset (Fin n) := univ.filter fun v => ∃ s ∈ Saug, cycleDist n v s ≤ 2 * q
  let Good : Finset (Fin n) := univ.filter fun v => IsSafeVertex hn0 q S v
  have hBad_card : #Bad ≤ (4 * q + 1) * #Saug := by
    have hsub : Bad ⊆ Saug.biUnion fun s =>
        (univ : Finset (Fin (4 * q + 1))).image (fun j => cycleOffset hn0 (2 * q) s j.1) := by
      intro v hv
      rcases (mem_filter.mp hv).2 with ⟨s, hs, hdist⟩
      rw [mem_biUnion]
      refine ⟨s, hs, mem_image.mpr ?_⟩
      -- Show `v = cycleOffset hn0 (2 * q) s j` for some `j ≤ 4 * q`
      simp only [cycleDist] at hdist
      have hvlt := v.2; have hslt := s.2
      have hmin := min_le_iff.mp hdist
      rcases lt_or_ge ((v.1 + n - s.1) % n) ((s.1 + n - v.1) % n) with hlt | hge
      · have hd : (v.1 + n - s.1) % n ≤ 2 * q := by
          rw [min_eq_left (le_of_lt hlt)] at hdist; exact hdist
        let d := (v.1 + n - s.1) % n
        refine ⟨⟨2 * q + d, by omega⟩, mem_univ _, Fin.ext ?_⟩
        rw [cycleOffset_val]
        have h1 : s.1 + (2 * q + d) + 2 * q * n - 2 * q = s.1 + d + 2 * q * n := by omega
        rw [h1, Nat.add_mul_mod_self_right]
        dsimp only [d]
        rw [Nat.add_mod_mod]
        have h2 : s.1 + (v.1 + n - s.1) = v.1 + n := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hvlt]
      · have hd : (s.1 + n - v.1) % n ≤ 2 * q := by rw [min_eq_right hge] at hdist; exact hdist
        let d := (s.1 + n - v.1) % n
        refine ⟨⟨2 * q - d, by omega⟩, mem_univ _, Fin.ext ?_⟩
        rw [cycleOffset_val]
        have h1 : s.1 + (2 * q - d) + 2 * q * n - 2 * q = s.1 + n - d + (2 * q - 1) * n := by
          have h2qn : 2 * q * n = n + (2 * q - 1) * n := by
            have h2q : 1 ≤ 2 * q := by omega
            calc 2 * q * n = (1 + (2 * q - 1)) * n := by congr 1; omega
              _ = n + (2 * q - 1) * n := by ring
          have h2q_le : 2 * q ≤ n := by omega
          omega
        rw [h1, Nat.add_mul_mod_self_right]
        by_cases hvs : v.1 ≤ s.1
        · have hd_eq : d = s.1 - v.1 := by
            dsimp only [d]
            have : s.1 + n - v.1 = (s.1 - v.1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hd_eq]
          have : s.1 + n - (s.1 - v.1) = v.1 + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hvlt]
        · have hd_eq : d = s.1 + n - v.1 := by
            dsimp only [d]; exact Nat.mod_eq_of_lt (by omega)
          rw [hd_eq]
          have : s.1 + n - (s.1 + n - v.1) = v.1 := by omega
          rw [this, Nat.mod_eq_of_lt hvlt]
    calc
      #Bad ≤ #(Saug.biUnion fun s =>
          (univ : Finset (Fin (4 * q + 1))).image (fun j => cycleOffset hn0 (2 * q) s j.1)) :=
        Finset.card_le_card hsub
      _ ≤ ∑ s ∈ Saug, #((univ : Finset (Fin (4 * q + 1))).image
            (fun j => cycleOffset hn0 (2 * q) s j.1)) := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Saug, (4 * q + 1) :=
          Finset.sum_le_sum fun _ _ => (Finset.card_image_le).trans (by simp)
      _ = (4 * q + 1) * #Saug := by simp [mul_comm]
  -- Left-endpoints of maximal safe runs: `v ∈ Good` whose predecessor `v - 1` is in `Bad`
  have hzero_bad : ⟨0, hn0⟩ ∈ Bad := by
    rw [mem_filter]
    exact ⟨mem_univ _, ⟨0, hn0⟩, mem_insert_self _ _, by rw [cycleDist_self]; omega⟩
  have hlast_bad : ⟨n - 1, by omega⟩ ∈ Bad := by
    rw [mem_filter]
    exact ⟨mem_univ _, ⟨n - 1, by omega⟩, mem_insert_of_mem (mem_insert_self _ _),
      by rw [cycleDist_self]; omega⟩
  let Starts : Finset (Fin n) :=
    Good.filter fun a => ∃ h : 0 < a.1, ⟨a.1 - 1, by omega⟩ ∈ Bad
  have hStarts_card : #Starts ≤ #Saug := by
    have hsub : Starts ⊆ Saug.image fun s => cycleOffset hn0 (2 * q) s (4 * q + 1) := by
      intro a ha
      rw [mem_filter] at ha
      obtain ⟨haGood, ⟨ha0, hprevBad⟩⟩ := ha
      have haSafe : IsSafeVertex hn0 q S a := (mem_filter.mp haGood).2
      rcases (mem_filter.mp hprevBad).2 with ⟨s, hs, hdist⟩
      rw [mem_image]
      refine ⟨s, hs, Fin.ext ?_⟩
      -- Since `cycleDist n (a - 1) s ≤ 2 * q` and `cycleDist n a s > 2 * q`,
      -- `(a - 1)` MUST be `cycleOffset hn0 (2 * q) s (4 * q)` = `(s + 2 * q) % n`!
      have haSafe_s : 2 * q < cycleDist n a s := haSafe s hs
      have h4q : 4 * q + 2 < n := h2q_le_n
      have hccw : ∀ x y : ℕ, x < n → y < n → (x + n - y) % n =
          if y ≤ x then x - y else x + n - y := by
        intro x y hx hy
        by_cases h : y ≤ x
        · simp only [h, ↓reduceIte]
          have : x + n - y = (x - y) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
      have ha_lt := a.2; have hs_lt := s.2
      simp only [cycleDist] at hdist haSafe_s
      rw [hccw (a.1 - 1) s.1 (by omega) hs_lt, hccw s.1 (a.1 - 1) hs_lt (by omega)] at hdist
      rw [hccw a.1 s.1 ha_lt hs_lt, hccw s.1 a.1 hs_lt ha_lt] at haSafe_s
      rw [cycleOffset_val]
      have h1 : s.1 + (4 * q + 1) + 2 * q * n - 2 * q = s.1 + (2 * q + 1) + 2 * q * n := by omega
      rw [h1, Nat.add_mul_mod_self_right]
      by_cases hwrap : s.1 + (2 * q + 1) < n
      · rw [Nat.mod_eq_of_lt hwrap]
        split_ifs at hdist haSafe_s <;> omega
      · have hmod : (s.1 + (2 * q + 1)) % n = s.1 + (2 * q + 1) - n := by
          calc (s.1 + (2 * q + 1)) % n
              = ((s.1 + (2 * q + 1) - n) + n) % n := congrArg (· % n) (by omega)
            _ = (s.1 + (2 * q + 1) - n) % n := Nat.add_mod_right _ _
            _ = s.1 + (2 * q + 1) - n := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        split_ifs at hdist haSafe_s <;> omega
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- Every vertex in `Good \ inChunk` belongs to a short safe run starting at some `a ∈ Starts`,
  -- hence lies within `< q ^ 2` steps to the right of some `a ∈ Starts`.
  let ShortGood : Finset (Fin n) := Good \ inChunk
  let coverItem : Fin n → ℕ → Fin n := fun a j => ⟨min (a.1 + j) (n - 1), by omega⟩
  let coverSet : Finset (Fin n) :=
    Starts.biUnion fun a => (Finset.range (q ^ 2)).image (coverItem a)
  have hShort_sub : ShortGood ⊆ coverSet := by
    intro v hv
    rw [mem_sdiff] at hv
    obtain ⟨hvGood, hvNotChunk⟩ := hv
    have hvSafe : IsSafeVertex hn0 q S v := (mem_filter.mp hvGood).2
    -- Find maximal contiguous safe interval `[a, b]` containing `v`
    have hBad0 : ¬ IsSafeVertex hn0 q S ⟨0, hn0⟩ := by
      intro h; have := h ⟨0, hn0⟩ (mem_insert_self _ _); rw [cycleDist_self] at this; omega
    have hBadLast : ¬ IsSafeVertex hn0 q S ⟨n - 1, by omega⟩ := by
      intro h; have := h ⟨n - 1, by omega⟩ (mem_insert_of_mem (mem_insert_self _ _))
      rw [cycleDist_self] at this; omega
    have hvpos : 0 < v.1 := by
      by_contra h0
      have hv0 : v = ⟨0, hn0⟩ := Fin.ext (by dsimp; omega)
      exact hBad0 (hv0 ▸ hvSafe)
    have hvltlast : v.1 < n - 1 := by
      by_contra h1
      have hvlast : v = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := v.2; omega)
      exact hBadLast (hvlast ▸ hvSafe)
    -- Left bad boundary: largest `l < v.1` which is NOT safe
    let leftBads : Finset (Fin n) := Bad.filter (fun w => w.1 < v.1)
    have hleft_ne : leftBads.Nonempty :=
      ⟨⟨0, hn0⟩, mem_filter.mpr ⟨hzero_bad, hvpos⟩⟩
    let l := leftBads.max' hleft_ne
    have hl_mem : l ∈ leftBads := Finset.max'_mem leftBads hleft_ne
    have hl_bad : l ∈ Bad := (mem_filter.mp hl_mem).1
    have hl_lt : l.1 < v.1 := (mem_filter.mp hl_mem).2
    -- Right bad boundary: smallest `r > v.1` which is NOT safe
    let rightBads : Finset (Fin n) := Bad.filter (fun w => v.1 < w.1)
    have hright_ne : rightBads.Nonempty :=
      ⟨⟨n - 1, by omega⟩, mem_filter.mpr ⟨hlast_bad, hvltlast⟩⟩
    let r := rightBads.min' hright_ne
    have hr_mem : r ∈ rightBads := Finset.min'_mem rightBads hright_ne
    have hr_gt : v.1 < r.1 := (mem_filter.mp hr_mem).2
    let a : Fin n := ⟨l.1 + 1, by omega⟩
    let b : ℕ := r.1 - 1
    have hall_safe : ∀ w : Fin n, a.1 ≤ w.1 → w.1 ≤ b → IsSafeVertex hn0 q S w := by
      intro w hwa hwb
      by_contra hns
      have hwBad : w ∈ Bad := by
        rw [mem_filter]
        refine ⟨mem_univ w, ?_⟩
        simp only [IsSafeVertex, not_forall, not_lt] at hns
        rcases hns with ⟨s, hs, hd⟩
        exact ⟨s, hs, hd⟩
      by_cases hwv : w.1 < v.1
      · have hle : w ≤ l := Finset.le_max' leftBads w (mem_filter.mpr ⟨hwBad, hwv⟩)
        have : w.1 ≤ l.1 := hle
        dsimp only [a] at hwa
        omega
      · by_cases hweq : w.1 = v.1
        · exact hns (Fin.ext hweq ▸ hvSafe)
        · have hge : r ≤ w := Finset.min'_le rightBads w (mem_filter.mpr ⟨hwBad, by omega⟩)
          have : r.1 ≤ w.1 := hge
          dsimp only [b] at hwb
          omega
    have haStarts : a ∈ Starts := by
      rw [mem_filter]
      refine ⟨mem_filter.mpr ⟨mem_univ a, hall_safe a le_rfl (by dsimp only [a, b]; omega)⟩,
        by dsimp only [a]; omega, ?_⟩
      convert hl_bad using 1
      apply Fin.ext
      dsimp only [a]
      omega
    have hshort : b + 1 < a.1 + q ^ 2 := by
      by_contra hlong
      push Not at hlong
      have hchunk : IsChunk hn0 q S a.1 b :=
        ⟨by dsimp only [b]; omega, hlong, hall_safe⟩
      have hvIn : v ∈ inChunk := by
        rw [mem_filter]
        exact ⟨mem_univ v, a.1, b, hchunk, by dsimp only [a]; omega, by dsimp only [b]; omega⟩
      exact hvNotChunk hvIn
    rw [mem_biUnion]
    refine ⟨a, haStarts, mem_image.mpr ⟨v.1 - a.1,
      Finset.mem_range.mpr (by dsimp only [a, b] at *; omega),
      Fin.ext (by dsimp only [coverItem, a, b] at *; omega)⟩⟩
  have hShort_card : #ShortGood ≤ q ^ 2 * #Starts := by
    calc
      #ShortGood ≤ #coverSet := Finset.card_le_card hShort_sub
      _ ≤ ∑ a ∈ Starts, #((Finset.range (q ^ 2)).image (coverItem a)) := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ Starts, q ^ 2 :=
          Finset.sum_le_sum fun _ _ => (Finset.card_image_le).trans (by simp)
      _ = q ^ 2 * #Starts := by simp [mul_comm]
  -- Partition `univ = Bad ∪ ShortGood ∪ inChunk`
  have hcover : (univ : Finset (Fin n)) ⊆ Bad ∪ ShortGood ∪ inChunk := by
    intro v _
    by_cases hv : IsSafeVertex hn0 q S v
    · by_cases hc : v ∈ inChunk
      · exact mem_union_right _ hc
      · exact mem_union_left _
          (mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ v, hv⟩, hc⟩))
    · have hvBad : v ∈ Bad := by
        rw [mem_filter]
        refine ⟨mem_univ v, ?_⟩
        simp only [IsSafeVertex, not_forall, not_lt] at hv
        rcases hv with ⟨s, hs, hd⟩
        exact ⟨s, hs, hd⟩
      exact mem_union_left _ (mem_union_left _ hvBad)
  have htotal : n ≤ #Bad + #ShortGood + #inChunk := by
    calc
      n = #(univ : Finset (Fin n)) := by simp
      _ ≤ #(Bad ∪ ShortGood ∪ inChunk) := Finset.card_le_card hcover
      _ ≤ #(Bad ∪ ShortGood) + #inChunk := Finset.card_union_le _ _
      _ ≤ #Bad + #ShortGood + #inChunk := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hnotChunk : #Bad + #ShortGood ≤ (#S + 2) * (q ^ 2 + 4 * q + 1) := by
    calc
      #Bad + #ShortGood ≤ (4 * q + 1) * #Saug + q ^ 2 * #Starts :=
        Nat.add_le_add hBad_card hShort_card
      _ ≤ (4 * q + 1) * #Saug + q ^ 2 * #Saug :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hStarts_card) _
      _ = #Saug * (q ^ 2 + 4 * q + 1) := by ring
      _ ≤ (#S + 2) * (q ^ 2 + 4 * q + 1) := Nat.mul_le_mul_right _ hSaug_le
  -- Arithmetic check: `q ^ 2 * ((#S + 2) * (q ^ 2 + 4 * q + 1)) ≤ n` for `q ≥ 10`, `n ≥ 8 * q ^ 4`
  have harith : q ^ 2 * ((#S + 2) * (q ^ 2 + 4 * q + 1)) ≤ n := by
    have hpoly : q ^ 2 + 4 * q + 1 ≤ 2 * q ^ 2 := by nlinarith
    have hterm1 : 2 * (q ^ 2 * (#S * (q ^ 2 + 4 * q + 1))) ≤ n := by
      have h5 : 4 * q ^ 4 ≤ q ^ 5 := by
        calc 4 * q ^ 4 ≤ 10 * q ^ 4 := Nat.mul_le_mul_right (q ^ 4) (by omega)
          _ ≤ q * q ^ 4 := Nat.mul_le_mul_right (q ^ 4) hq
          _ = q ^ 5 := by ring
      calc
        2 * (q ^ 2 * (#S * (q ^ 2 + 4 * q + 1)))
            ≤ 2 * (q ^ 2 * (#S * (2 * q ^ 2))) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (q ^ 2) (Nat.mul_le_mul_left #S hpoly))
        _ = (4 * q ^ 4) * #S := by ring
        _ ≤ q ^ 5 * #S := Nat.mul_le_mul_right #S h5
        _ ≤ n := hS
    have hterm2 : 2 * (q ^ 2 * (2 * (q ^ 2 + 4 * q + 1))) ≤ n := by
      calc
        2 * (q ^ 2 * (2 * (q ^ 2 + 4 * q + 1)))
            ≤ 2 * (q ^ 2 * (2 * (2 * q ^ 2))) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (q ^ 2) (Nat.mul_le_mul_left 2 hpoly))
        _ = 8 * q ^ 4 := by ring
        _ ≤ n := hn
    have hsum : 2 * (q ^ 2 * ((#S + 2) * (q ^ 2 + 4 * q + 1))) =
        2 * (q ^ 2 * (#S * (q ^ 2 + 4 * q + 1))) + 2 * (q ^ 2 * (2 * (q ^ 2 + 4 * q + 1))) := by
      ring
    omega
  have hmul : q ^ 2 * (#Bad + #ShortGood) ≤ n :=
    (Nat.mul_le_mul_left (q ^ 2) hnotChunk).trans harith
  have hq2_pos : 1 ≤ q ^ 2 := by nlinarith
  have h1 : q ^ 2 * n ≤ q ^ 2 * (#Bad + #ShortGood) + q ^ 2 * #inChunk := by
    calc q ^ 2 * n ≤ q ^ 2 * ((#Bad + #ShortGood) + #inChunk) := Nat.mul_le_mul_left _ htotal
      _ = q ^ 2 * (#Bad + #ShortGood) + q ^ 2 * #inChunk := by ring
  have hsub : (q ^ 2 - 1) * n + n = q ^ 2 * n := by
    calc (q ^ 2 - 1) * n + n = (q ^ 2 - 1 + 1) * n := by ring
      _ = q ^ 2 * n := by congr 1; omega
  omega

/-! ### 3. Main Lower Bound Theorems (`thm:lb:v2`, `thm:main:v3`) -/

/-- **Theorem `thm:lb:v2` (`main.tex:716-719`)**: for any query bound `q`, random-bit budget `r`,
and cycle size `n` satisfying `2 ^ r * 2 ^ ((max q 10) ^ 6) ≤ n`, there exists a finite label-set
threshold `N₀` (depending only on `n, q, r`) such that for every `N ≥ N₀` and every `q`-query
`r`-bit cut-function partition oracle `alg` on `cycleGraph n`, there exists an injective labeling
`L : Fin n ↪ Fin N` on which EVERY seed `seed : Fin r → Bool` (i.e. with probability `1`) cuts at
least `0.99 * n` vertices (`99 * n ≤ 100 * #cut`). -/
theorem theorem_lower_bound_v2 (q r n : ℕ) (hn : 2 ^ r * 2 ^ ((max q 10) ^ 6) ≤ n) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (hn3 : 3 ≤ n) (alg : (Fin r → Bool) → Fin N → QueryTree n 2 N Bool q),
        IsCutPartitionOracle n N q r hn3 alg →
        ∃ L : Fin n ↪ Fin N, ∀ seed : Fin r → Bool,
          99 * n ≤ 100 * #((univ : Finset (Fin n)).filter fun v =>
            (alg seed (L v)).eval (GeneralLabelInstance.cycleInstance hn3 L) = true) := by
  classical
  let q' := max q 10
  have hq'10 : 10 ≤ q' := le_max_right q 10
  have hqq' : q ≤ q' := le_max_left q 10
  obtain ⟨N₀, hN₀⟩ := claim_index_bound n q' r hn
  refine ⟨N₀, fun N hNN hn3 alg horacle => ?_⟩
  have hn0 : 0 < n := by omega
  -- Lift each query tree to depth `q'` and convert to a `CanonicalTree n q'`
  let alg' : (Fin r → Bool) → Fin N → QueryTree n 2 N Bool q' :=
    fun seed x => (alg seed x).weaken hqq'
  let bT : (Fin r → Bool) → CanonicalTree n q' :=
    fun seed => simulateByCanonical hn3 (alg' seed)
  obtain ⟨C, hCcard, hCcomp, hCidx⟩ := hN₀ N hNN bT
  let L : Fin n ↪ Fin N := (C.orderEmbOfFin hCcard).toEmbedding
  let S : Finset (Fin n) :=
    (univ : Finset (Fin r → Bool)).biUnion fun seed => (bT seed).usedIndices C
  have h8q4 : 8 * q' ^ 4 ≤ n := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    have h2 : 8 * q' ^ 4 ≤ 2 ^ (q' ^ 6) := by
      have hq4 : 8 * q' ^ 4 ≤ q' ^ 5 := by
        calc 8 * q' ^ 4 ≤ 10 * q' ^ 4 := Nat.mul_le_mul_right _ (by omega)
          _ ≤ q' * q' ^ 4 := Nat.mul_le_mul_right _ hq'10
          _ = q' ^ 5 := by ring
      have hq5 : q' ^ 5 ≤ q' ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      exact hq4.trans (hq5.trans Nat.lt_two_pow_self.le)
    calc 8 * q' ^ 4 ≤ 2 ^ (q' ^ 6) := h2
      _ = 1 * 2 ^ (q' ^ 6) := (one_mul _).symm
      _ ≤ 2 ^ r * 2 ^ (q' ^ 6) := Nat.mul_le_mul_right _ h1
      _ ≤ n := hn
  have h4q3 : 4 * q' + 3 ≤ n := by
    have hq'le : q' ≤ q' ^ 4 := by
      have : 1 ≤ q' ^ 3 := Nat.one_le_pow 3 q' (by omega)
      calc q' = q' * 1 := (mul_one q').symm
        _ ≤ q' * q' ^ 3 := Nat.mul_le_mul_left q' this
        _ = q' ^ 4 := by ring
    omega
  obtain ⟨inChunk, hinChunk, hcov⟩ := claim_chunk_coverage hq'10 h8q4 S hCidx
  refine ⟨L, fun seed => ?_⟩
  let cutSet : Finset (Fin n) :=
    univ.filter fun v => (alg seed (L v)).eval (GeneralLabelInstance.cycleInstance hn3 L) = true
  -- Every vertex in a chunk must be cut!
  have hsub : inChunk ⊆ cutSet := by
    intro v hv
    rcases (hinChunk v).mp hv with ⟨a, b, hchunk, hva, hvb⟩
    have hsim : ∀ w : Fin n, (bT seed).eval hn0 L w =
        (alg seed (L w)).eval (GeneralLabelInstance.cycleInstance hn3 L) := by
      intro w
      have h := simulateByCanonical_eval hn3 (alg' seed)
        (fun x => QueryTree.onlyDiscovered_weaken hqq' (horacle.onlyDiscovered seed x)) L w
      simpa [bT, alg', QueryTree.eval_weaken] using h
    -- By `horacle.component_size_le`, some vertex in `[a, a + q]` is cut
    have ha_lt : a < n := lt_of_le_of_lt (le_trans hva hvb) hchunk.end_lt
    obtain ⟨j, hj⟩ := horacle.component_size_le seed L ⟨a, ha_lt⟩
    have hj_lt : a + j.1 < n := by
      have hq2 : q + 1 ≤ q' ^ 2 := by nlinarith
      have : a + j.1 ≤ b := by have := j.2; have := hchunk.len_ge; omega
      exact lt_of_le_of_lt this hchunk.end_lt
    let u : Fin n := ⟨a + j.1, hj_lt⟩
    have hu_mod : (⟨(a + j.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u :=
      Fin.ext (Nat.mod_eq_of_lt hj_lt)
    rw [hu_mod] at hj
    have hua : a ≤ u.1 := Nat.le_add_right a j.1
    have hub : u.1 ≤ b := by
      have hq2 : q + 1 ≤ q' ^ 2 := by nlinarith
      have := j.2; have := hchunk.len_ge; dsimp only [u]; omega
    have hdist_eq : (bT seed).eval hn0 L u = (bT seed).eval hn0 L v :=
      claim_dist_chunk h4q3 C hCcard S (bT seed) (hCcomp seed)
        (Finset.subset_biUnion_of_mem (fun s => (bT s).usedIndices C) (mem_univ seed))
        hchunk u v hua hub hva hvb
    rw [mem_filter]
    refine ⟨mem_univ v, ?_⟩
    rw [← hsim v, ← hdist_eq, hsim u, hj]
  have hle_cut : #inChunk ≤ #cutSet := Finset.card_le_card hsub
  have h100 : 100 ≤ q' ^ 2 := by nlinarith
  have h99 : 99 * (q' ^ 2) ≤ 100 * (q' ^ 2 - 1) := by omega
  have hchain : 99 * q' ^ 2 * n ≤ 100 * q' ^ 2 * #cutSet := by
    calc
      99 * q' ^ 2 * n = (99 * q' ^ 2) * n := by ring
      _ ≤ (100 * (q' ^ 2 - 1)) * n := Nat.mul_le_mul_right n h99
      _ = 100 * ((q' ^ 2 - 1) * n) := by ring
      _ ≤ 100 * (q' ^ 2 * #inChunk) := Nat.mul_le_mul_left 100 hcov
      _ ≤ 100 * (q' ^ 2 * #cutSet) := Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left _ hle_cut)
      _ = 100 * q' ^ 2 * #cutSet := by ring
  have hq2pos : 0 < q' ^ 2 := by nlinarith
  have hcancel : q' ^ 2 * (99 * n) ≤ q' ^ 2 * (100 * #cutSet) := by linarith
  exact Nat.le_of_mul_le_mul_left hcancel hq2pos

/-- Build a `(T + 2)`-query cut-function tree on `cycleGraph n` from a `T`-query partition oracle
tree: query both neighbors of `x` and run the partition oracle on `x`, marking `x` as cut iff at
least one neighbor of `x` lies outside `x`'s returned component. -/
def partitionToCutTree {n N T : ℕ}
    (partTree : Fin N → QueryTree n 2 N (Finset (Fin N)) T) (x : Fin N) :
    QueryTree n 2 N Bool (T + 2) :=
  QueryTree.nbrQuery x 0 fun o₀ =>
    QueryTree.nbrQuery x 1 fun o₁ =>
      (partTree x).map fun comp =>
        match o₀, o₁ with
        | some y₀, some y₁ => decide (y₀ ∉ comp ∨ y₁ ∉ comp)
        | _, _ => true

/-- On any `cycleInstance` with `T + 3 ≤ n ≤ N`, a valid partition oracle induces a valid
`(T + 2)`-query cut oracle whose cut set has size at most `2 * crossingEdgeCount`. -/
theorem partitionToCutTree_isCut {n N T r : ℕ} (hn3 : 3 ≤ n) (hTn : T + 3 ≤ n) (hnN : n ≤ N)
    (ε : ℝ) (alg : (Fin r → Bool) → Fin N → QueryTree n 2 N (Finset (Fin N)) T)
    (horacle : ∀ L : Fin n ↪ Fin N,
      IsPartitionOracleOn ε (GeneralLabelInstance.cycleInstance hn3 L) alg) :
    IsCutPartitionOracle n N (T + 2) r hn3 (fun seed x => partitionToCutTree (alg seed) x) ∧
    ∀ (L : Fin n ↪ Fin N) (seed : Fin r → Bool),
      #((univ : Finset (Fin n)).filter fun v =>
          (partitionToCutTree (alg seed) (L v)).eval (GeneralLabelInstance.cycleInstance hn3 L) =
            true) ≤
        2 * crossingEdgeCount (cycleGraph n)
          (fun v => pullBackLabels (GeneralLabelInstance.cycleInstance hn3 L)
            ((alg seed (L v)).eval (GeneralLabelInstance.cycleInstance hn3 L))) := by
  classical
  have heval_cut : ∀ (L : Fin n ↪ Fin N) (seed : Fin r → Bool) (v : Fin n),
      let inst := GeneralLabelInstance.cycleInstance hn3 L
      let comp := pullBackLabels inst ((alg seed (L v)).eval inst)
      ((partitionToCutTree (alg seed) (L v)).eval inst = true) ↔
        (GeneralLabelInstance.cyclePred v ∉ comp ∨ GeneralLabelInstance.cycleSucc v ∉ comp) := by
    intro L seed v inst comp
    simp only [partitionToCutTree, QueryTree.eval_nbrQuery, QueryTree.eval_map]
    have h0 : inst.nbrQuery (L v) 0 = some (L (GeneralLabelInstance.cyclePred v)) := by
      have := inst.nbrQuery_label v 0
      simpa [inst] using this
    have h1 : inst.nbrQuery (L v) 1 = some (L (GeneralLabelInstance.cycleSucc v)) := by
      have := inst.nbrQuery_label v 1
      simpa [inst] using this
    rw [h0, h1]
    simp [comp, mem_pullBackLabels, inst]
  constructor
  · refine ⟨fun seed x => ?_, fun seed L start => ?_⟩
    · refine QueryTree.onlyDiscovered_nbrQuery (mem_singleton_self x) fun o₀ => ?_
      refine QueryTree.onlyDiscovered_nbrQuery
        (by cases o₀ <;> simp) fun o₁ => ?_
      refine QueryTree.onlyDiscovered_map _ (QueryTree.onlyDiscovered_mono ?_
        ((horacle (Fin.castLEEmb hnN)).onlyDiscovered seed x))
      cases o₀ <;> cases o₁ <;> intro y hy <;> simp at hy ⊢ <;> tauto
    · by_contra hnone
      push Not at hnone
      let inst := GeneralLabelInstance.cycleInstance hn3 L
      let comp := pullBackLabels inst ((alg seed (L start)).eval inst)
      have hn0 : 0 < n := by omega
      let arc : Fin (T + 3) → Fin n := fun j => ⟨(start.1 + j.1) % n, Nat.mod_lt _ hn0⟩
      have hsucc : ∀ j : Fin (T + 3), (hj : j.1 + 1 < T + 3) →
          GeneralLabelInstance.cycleSucc (arc j) = arc ⟨j.1 + 1, hj⟩ := by
        intro j hj
        have : NeZero n := ⟨by omega⟩
        rw [GeneralLabelInstance.cycleSucc_eq_add_one]
        apply Fin.ext
        simp only [Fin.val_add, arc, Fin.val_one' n, Nat.mod_add_mod, Nat.add_mod_mod]
        congr 1
      have hmem : ∀ (m : ℕ) (hm : m < T + 3), arc ⟨m, hm⟩ ∈ comp := by
        intro m
        induction m with
        | zero =>
            intro _
            have h0 : arc ⟨0, by omega⟩ = start := Fin.ext (by simp [arc, Nat.mod_eq_of_lt start.2])
            rw [h0]
            simpa [comp, inst, GeneralLabelInstance.cycleInstance_label] using
              (horacle L).mem_self seed start
        | succ m ih =>
            intro hm
            have hm' : m < T + 3 := by omega
            have hprev := ih hm'
            have hcut_false : (partitionToCutTree (alg seed) (L (arc ⟨m, hm'⟩))).eval inst ≠ true :=
              hnone ⟨m, hm'⟩
            have hboth : GeneralLabelInstance.cyclePred (arc ⟨m, hm'⟩) ∈ pullBackLabels inst
                ((alg seed (L (arc ⟨m, hm'⟩))).eval inst) ∧
              GeneralLabelInstance.cycleSucc (arc ⟨m, hm'⟩) ∈ pullBackLabels inst
                ((alg seed (L (arc ⟨m, hm'⟩))).eval inst) := by
              have hiff := heval_cut L seed (arc ⟨m, hm'⟩)
              by_contra hnot
              exact hcut_false (hiff.mpr (by tauto))
            have hsame : pullBackLabels inst ((alg seed (L (arc ⟨m, hm'⟩))).eval inst) = comp := by
              have h := (horacle L).consistent seed start (arc ⟨m, hm'⟩)
              simp only [GeneralLabelInstance.cycleInstance_label] at h
              exact h hprev
            rw [hsame, hsucc ⟨m, hm'⟩ hm] at hboth
            exact hboth.2
      have harc_inj : Function.Injective arc := by
        intro j₁ j₂ heq
        have hval : (start.1 + j₁.1) % n = (start.1 + j₂.1) % n := congrArg Fin.val heq
        have h1 := start.2; have h2 := j₁.2; have h3 := j₂.2
        have hmod : ∀ a : ℕ, a < n → (start.1 + a) % n =
            if start.1 + a < n then start.1 + a else start.1 + a - n := by
          intro a ha
          by_cases hlt : start.1 + a < n
          · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
          · simp only [hlt, ↓reduceIte]
            calc (start.1 + a) % n
                = ((start.1 + a - n) + n) % n := congrArg (· % n) (by omega)
              _ = (start.1 + a - n) % n := Nat.add_mod_right _ _
              _ = start.1 + a - n := Nat.mod_eq_of_lt (by omega)
        rw [hmod j₁.1 (by omega), hmod j₂.1 (by omega)] at hval
        split_ifs at hval <;> exact Fin.ext (by omega)
      have hsub : (univ : Finset (Fin (T + 3))).image arc ⊆ comp := by
        intro v hv
        rcases mem_image.mp hv with ⟨j, _, rfl⟩
        exact hmem j.1 j.2
      have hge : T + 3 ≤ #comp := by
        calc T + 3 = #((univ : Finset (Fin (T + 3))).image arc) := by
              rw [Finset.card_image_of_injective _ harc_inj]; simp
          _ ≤ #comp := Finset.card_le_card hsub
      have hcard_le : #comp ≤ T := by
        simpa [comp, inst, GeneralLabelInstance.cycleInstance_label] using
          (horacle L).card_le seed start
      omega
  · intro L seed
    let inst := GeneralLabelInstance.cycleInstance hn3 L
    let P : Fin n → Finset (Fin n) := fun v => pullBackLabels inst ((alg seed (L v)).eval inst)
    let cutSet := (univ : Finset (Fin n)).filter fun v =>
      (partitionToCutTree (alg seed) (L v)).eval inst = true
    let dirCross := (univ : Finset (Fin n × Fin n)).filter fun p =>
      (cycleGraph n).Adj p.1 p.2 ∧ P p.1 ≠ P p.2
    have h2 := two_mul_crossingEdgeCount (cycleGraph n) P
    rw [h2]
    have hsub : cutSet ⊆ dirCross.image Prod.fst := by
      intro v hv
      rw [mem_filter] at hv
      have hne_or := (heval_cut L seed v).mp hv.2
      have hPself : ∀ w, w ∈ P w := fun w => by
        simpa [P, inst, GeneralLabelInstance.cycleInstance_label] using (horacle L).mem_self seed w
      rcases hne_or with hpred | hsucc
      · have hadj : (cycleGraph n).Adj v (GeneralLabelInstance.cyclePred v) := by
          have : (inst.nbr v 0) = some (GeneralLabelInstance.cyclePred v) :=
            GeneralLabelInstance.cycleInstance_nbr_zero hn3 L v
          have h1 := (inst.mem_nbr_iff v (GeneralLabelInstance.cyclePred v)).mp ⟨0, this⟩
          rwa [GeneralLabelInstance.cycleInstance_graph hn3 L] at h1
        have hPne : P v ≠ P (GeneralLabelInstance.cyclePred v) := fun heq => by
          change GeneralLabelInstance.cyclePred v ∉ P v at hpred
          rw [heq] at hpred
          exact hpred (hPself (GeneralLabelInstance.cyclePred v))
        exact mem_image.mpr
          ⟨(v, GeneralLabelInstance.cyclePred v), mem_filter.mpr ⟨mem_univ _, hadj, hPne⟩, rfl⟩
      · have hadj : (cycleGraph n).Adj v (GeneralLabelInstance.cycleSucc v) := by
          have : (inst.nbr v 1) = some (GeneralLabelInstance.cycleSucc v) :=
            GeneralLabelInstance.cycleInstance_nbr_one hn3 L v
          have h1 := (inst.mem_nbr_iff v (GeneralLabelInstance.cycleSucc v)).mp ⟨1, this⟩
          rwa [GeneralLabelInstance.cycleInstance_graph hn3 L] at h1
        have hPne : P v ≠ P (GeneralLabelInstance.cycleSucc v) := fun heq => by
          change GeneralLabelInstance.cycleSucc v ∉ P v at hsucc
          rw [heq] at hsucc
          exact hsucc (hPself (GeneralLabelInstance.cycleSucc v))
        exact mem_image.mpr
          ⟨(v, GeneralLabelInstance.cycleSucc v), mem_filter.mpr ⟨mem_univ _, hadj, hPne⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Theorem `thm:main:v3` (`main.tex:535-537`)**: let `P` be any bounded-degree (`d = 2`) graph
family containing all cycles `cycleGraph n` (`n ≥ 3`), and let `0 < ε < 99 / 400` (in particular
any `0 < ε ≤ 1 / 5`). Then no `(ε, T, seedLen)`-partition oracle in the `General-Label-Model` for
`P` can have `O(1)` randomness complexity: for every constant `R : ℕ`, there exists `N₀` such that
for every `N ≥ N₀`, there exists `n ≤ N` (`3 ≤ n`) with `R < seedLen n N 2 ε`. -/
theorem theorem_main_lower_bound
    (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (hcycles : ∀ {n : ℕ}, 3 ≤ n → P (cycleGraph n))
    (ε : ℝ) (hε : ε < 99 / 400)
    (T : ℕ → ℝ → ℕ) (seedLen : ℕ → ℕ → ℕ → ℝ → ℕ)
    (horacle : IsGeneralLabelPartitionOracle 2 P ε T seedLen) :
    ∀ R : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ n : ℕ, 3 ≤ n ∧ n ≤ N ∧ R < seedLen n N 2 ε := by
  intro R
  let q := T 2 ε + 2
  let q' := max q 10
  let n := max (2 ^ R * 2 ^ (q' ^ 6)) (q + 3)
  have hn3 : 3 ≤ n := by omega
  have hnr : 2 ^ R * 2 ^ (q' ^ 6) ≤ n := le_max_left _ _
  -- Get Ramsey threshold for every `r ≤ R` simultaneously
  have hthresh : ∀ r : ℕ, r ≤ R →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ (alg : (Fin r → Bool) → Fin N → QueryTree n 2 N Bool q),
          IsCutPartitionOracle n N q r hn3 alg →
          ∃ L : Fin n ↪ Fin N, ∀ seed : Fin r → Bool,
            99 * n ≤ 100 * #((univ : Finset (Fin n)).filter fun v =>
              (alg seed (L v)).eval (GeneralLabelInstance.cycleInstance hn3 L) = true) := by
    intro r hr
    have hnr' : 2 ^ r * 2 ^ (q' ^ 6) ≤ n :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hr)).trans hnr
    obtain ⟨N₀, hN₀⟩ := theorem_lower_bound_v2 q r n hnr'
    exact ⟨N₀, fun N hNN alg h => hN₀ N hNN hn3 alg h⟩
  classical
  let Nmax : ℕ := max n ((Finset.range (R + 1)).sup fun r =>
    if hr : r ≤ R then (hthresh r hr).choose else 0)
  refine ⟨Nmax, fun N hNN => ?_⟩
  have hnN : n ≤ N := (le_max_left _ _).trans hNN
  refine ⟨n, hn3, hnN, ?_⟩
  by_contra hle
  push Not at hle
  let r := seedLen n N 2 ε
  obtain ⟨alg, halg⟩ := horacle n N hnN
  have hpart_all : ∀ L : Fin n ↪ Fin N,
      IsPartitionOracleOn ε (GeneralLabelInstance.cycleInstance hn3 L) alg := fun L => by
    apply halg
    rw [GeneralLabelInstance.cycleInstance_graph hn3 L]
    exact hcycles hn3
  have hTn : T 2 ε + 3 ≤ n := by
    have : q + 3 ≤ n := le_max_right _ _
    dsimp only [q] at this
    omega
  obtain ⟨hcut_oracle, hcut_le⟩ := partitionToCutTree_isCut hn3 hTn hnN ε alg hpart_all
  have hN_ge : (hthresh r hle).choose ≤ N := by
    have hmem : r ∈ Finset.range (R + 1) := Finset.mem_range.mpr (by omega)
    have hsup : (if hr : r ≤ R then (hthresh r hr).choose else 0) ≤
        (Finset.range (R + 1)).sup fun r' =>
          if hr : r' ≤ R then (hthresh r' hr).choose else 0 :=
      Finset.le_sup (f := fun r' => if hr : r' ≤ R then (hthresh r' hr).choose else 0) hmem
    have hle' : r ≤ R := hle
    rw [dite_eq_left_of_eq_true (eq_true hle')] at hsup
    exact hsup.trans ((le_max_right _ _).trans hNN)
  obtain ⟨L, hLcut⟩ := (hthresh r hle).choose_spec N hN_ge
    (fun seed x => partitionToCutTree (alg seed) x) hcut_oracle
  -- By `IsPartitionOracleOn.cut_bound`, there is at least one good seed with crossing edges ≤ 2 ε n
  have hcb := (hpart_all L).cut_bound
  dsimp only at hcb
  set good : Finset (Fin r → Bool) :=
    univ.filter fun seed =>
      (crossingEdgeCount (GeneralLabelInstance.cycleInstance hn3 L).graph
        (fun v => pullBackLabels (GeneralLabelInstance.cycleInstance hn3 L)
          ((alg seed ((GeneralLabelInstance.cycleInstance hn3 L).label v)).eval
            (GeneralLabelInstance.cycleInstance hn3 L))) : ℝ) ≤
        ε * (2 : ℝ) * (n : ℝ)
  have hgood_pos : 0 < #good := by
    have h2r : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
    have hposR : (0 : ℝ) < (#good : ℝ) := by linarith
    exact_mod_cast hposR
  obtain ⟨seed, hseed⟩ := Finset.card_pos.mp hgood_pos
  have hcross : (crossingEdgeCount (cycleGraph n)
      (fun v => pullBackLabels (GeneralLabelInstance.cycleInstance hn3 L)
        ((alg seed (L v)).eval (GeneralLabelInstance.cycleInstance hn3 L))) : ℝ) ≤
      ε * 2 * (n : ℝ) := by
    have h := (mem_filter.mp hseed).2
    simpa [GeneralLabelInstance.cycleInstance_graph, GeneralLabelInstance.cycleInstance_label]
      using h
  have hcut_hi : (#((univ : Finset (Fin n)).filter fun v =>
      (partitionToCutTree (alg seed) (L v)).eval (GeneralLabelInstance.cycleInstance hn3 L) =
        true) : ℝ) ≤ 4 * ε * (n : ℝ) := by
    have hleR : (#((univ : Finset (Fin n)).filter fun v =>
        (partitionToCutTree (alg seed) (L v)).eval (GeneralLabelInstance.cycleInstance hn3 L) =
          true) : ℝ) ≤
        2 * (crossingEdgeCount (cycleGraph n)
          (fun v => pullBackLabels (GeneralLabelInstance.cycleInstance hn3 L)
            ((alg seed (L v)).eval (GeneralLabelInstance.cycleInstance hn3 L))) : ℝ) := by
      exact_mod_cast hcut_le L seed
    linarith
  have hcut_lo : (99 : ℝ) * (n : ℝ) ≤
      100 * (#((univ : Finset (Fin n)).filter fun v =>
        (partitionToCutTree (alg seed) (L v)).eval (GeneralLabelInstance.cycleInstance hn3 L) =
          true) : ℝ) := by
    exact_mod_cast hLcut seed
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  nlinarith

/-- Concrete non-vacuity witness for `IsCutPartitionOracle`: the `6`-cycle with a `0`-bit
deterministic `1`-query oracle that cuts every vertex (`alg _ _ = .ret true`). -/
theorem nonvacuity_cut_partition_oracle :
    ∃ alg : (Fin 0 → Bool) → Fin 12 → QueryTree 6 2 12 Bool 1,
      IsCutPartitionOracle 6 12 1 0 (by omega) alg := by
  refine ⟨fun _ _ => .ret true, ?_⟩
  exact
    { onlyDiscovered := fun _ _ => QueryTree.onlyDiscovered_ret _ _
      component_size_le := fun _ _ _ => ⟨0, by simp [QueryTree.eval_ret]⟩ }

end

end Papers.arxiv_2605_23509
