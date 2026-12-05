module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finn A. Steinke, Luis M. B. Varona,
   "Efficient spectral bounds on the chromatic number of Hamming, Johnson, and Kneser graph
   powers", arXiv:2601.01962, https://arxiv.org/abs/2601.01962. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2601_01962.Preliminaries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: Hoffman Bound and Dynamic Programming for Hamming Graph Powers

Formalizes Section 3 of Finn A. Steinke and Luis M. B. Varona,
*"Efficient spectral bounds on the chromatic number of Hamming, Johnson, and Kneser graph powers"*
(`arXiv:2601.01962v1`):

1. **Hamming association scheme**: distance relations `hammingSchemeRel n q`,
   basis matrices `hammingBasisMatrix n q`, Bose--Mesner span `hammingBoseMesnerSpan n q`, proof
   that `hammingSchemeRel n q` forms a symmetric $n$-class association scheme, and decomposition of
   `((hammingGraphH n q).graphPower p).adjMatrix ℝ` as $\sum_{i=1}^p A_i^{(q)}$.
2. **Kravchuk polynomials**: polynomial definition `kravchukPoly i x n q` via
   `Ring.choose`, combinatorial evaluation at integer arguments $0 \le k \le n$, equivalence with
   `TauCeti.krawtchouk`, and generating-polynomial identity.
3. **Adjacency spectrum and Hoffman bound for $H(n, q)^p$**: simultaneous tensor-character
diagonalization of
   `hammingBasisMatrix n q i`, exact spectrum, maximum eigenvalue, negativity of the minimum
   eigenvalue, and closed-form Hoffman lower bound on $\chi(H(n, q)^p)$.
4. **Kravchuk recurrences and $O(np)$ dynamic programming**: two-term recurrences for
`kravchukPoly`, exact in-place descending
   dynamic programming algorithm `hammingHoffmanDP`, loop-invariant verification, chromatic lower
   bound soundness, and $p(2n + 2) = O(np)$ update / $O(n)$ space accounting.

## Main declarations

- `hammingSchemeRel`, `hammingBasisMatrix`, `hammingBoseMesnerSpan`,
  `isNClassAssociationScheme_hammingSchemeRel`, `isSymmRelAssociationScheme_hammingSchemeRel`,
  `adjMatrix_hammingGraphH_graphPower`
- `kravchukPoly`, `kravchukPoly_def`, `kravchukPoly_zero`, `kravchukPoly_at_zero`,
  `kravchukPoly_natCast_eq_sum_choose`, `kravchukPoly_natCast_eq_krawtchouk`
- `hammingMode`, `hammingWeight`, `hammingBasisMatrix_mulVec_hammingMode`,
  `hammingPowerEigenvalue`, `hamming_power_spectrum`, `hamming_power_hoffman_bound`
- `kravchukPoly_recurrence_zero`, `kravchukPoly_recurrence_pos`
- `HammingDPState`, `hammingDPStep`, `hammingDPRun`, `hammingHoffmanDP`,
  `hammingDPRun_invariant`, `hammingHoffmanDP_eq_closed_form`,
  `hammingHoffmanDP_le_chromaticNumber`, `hammingDPStepUpdates`, `hammingDPSpaceCells`,
  `hammingDPStepUpdates_eq`, `hammingDPStepUpdates_ten_three_five`

## Source correspondence

- `main.tex:368-377`: `hammingSchemeRel`, `hammingBasisMatrix`,
  `hammingBoseMesnerSpan`, `isNClassAssociationScheme_hammingSchemeRel`,
  `isSymmRelAssociationScheme_hammingSchemeRel`, `adjMatrix_hammingGraphH_graphPower`.
- `main.tex:380-383`: `kravchukPoly`, `kravchukPoly_def`, `kravchukPoly_zero`,
  `kravchukPoly_at_zero`, `kravchukPoly_natCast_eq_sum_choose`,
  `kravchukPoly_natCast_eq_krawtchouk`.
- `main.tex:387-407` and `main.tex:409-411`:
  `hammingMode`, `hammingWeight`, `hammingBasisMatrix_mulVec_hammingMode`,
  `hammingPowerEigenvalue`, `hamming_power_spectrum`.
- `main.tex:415-424`: `hamming_power_hoffman_bound`.
- `main.tex:430-486`: `kravchukPoly_recurrence_zero`,
  `kravchukPoly_recurrence_pos`.
- `main.tex:498-525`: `HammingDPState`, `hammingDPStep`, `hammingDPRun`,
  `hammingHoffmanDP`, `hammingDPRun_invariant`, `hammingHoffmanDP_eq_closed_form`,
  `hammingHoffmanDP_le_chromaticNumber`, `hammingDPStepUpdates`, `hammingDPSpaceCells`,
  `hammingDPStepUpdates_eq`, `hammingDPStepUpdates_ten_three_five`.

## Formalization Notes

None in Section 3.
-/

public section

namespace Papers.arxiv_2601_01962

open SimpleGraph

/-! ### 1. Hamming Association Scheme -/

/-- **Definition 8**: Distance-$i$ relation
$H_i^{(q)} = \{(u, v) \in \mathbb{Z}_q^n \times \mathbb{Z}_q^n \mid d_H(u, v) = i\}$ of the
$q$-ary $n$-class Hamming association scheme (`0 ≤ i ≤ n`). -/
def hammingSchemeRel (n q : ℕ) (i : Fin (n + 1)) :
    Set ((Fin n → Fin q) × (Fin n → Fin q)) :=
  {uv | hammingDist uv.1 uv.2 = i.val}

/-- Membership characterization for `hammingSchemeRel`. -/
@[simp, grind =]
theorem mem_hammingSchemeRel_iff {n q : ℕ} {i : Fin (n + 1)} {u v : Fin n → Fin q} :
    (u, v) ∈ hammingSchemeRel n q i ↔ hammingDist u v = i.val :=
  Iff.rfl

/-- Basis matrix $A_i^{(q)} \in \mathbb{R}^{q^n \times q^n}$ of the Hamming association scheme
(`main.tex:374-377`), equal to `1` on pairs at Hamming distance `i` and `0` elsewhere. -/
def hammingBasisMatrix (n q : ℕ) (i : Fin (n + 1)) :
    Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ :=
  Matrix.of fun u v ↦ if hammingDist u v = i.val then 1 else 0

/-- Entry evaluation of `hammingBasisMatrix` (`main.tex:374-377`). -/
@[simp, grind =]
theorem hammingBasisMatrix_apply (n q : ℕ) (i : Fin (n + 1)) (u v : Fin n → Fin q) :
    hammingBasisMatrix n q i u v = if hammingDist u v = i.val then 1 else 0 := by
  rfl

/-- Real Bose--Mesner span $\mathcal{A} = \mathrm{span}_{\mathbb{R}}\{A_i^{(q)}\}_{i=0}^n$ of the
Hamming association scheme (`main.tex:373`). -/
def hammingBoseMesnerSpan (n q : ℕ) :
    Submodule ℝ (Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ) :=
  Submodule.span ℝ (Set.range (hammingBasisMatrix n q))

private def pairPermOfEqOrNe {q : ℕ} (a b a' b' : Fin q) (hiff : a = b ↔ a' = b') :
    {π : Equiv.Perm (Fin q) // π a = a' ∧ π b = b'} := by
  classical
  let τ₁ : Equiv.Perm (Fin q) := Equiv.swap a a'
  by_cases hab : a = b
  · have hab' : a' = b' := hiff.mp hab
    refine ⟨τ₁, Equiv.swap_apply_left a a', ?_⟩
    rw [← hab, ← hab']
    exact Equiv.swap_apply_left a a'
  · have hab' : a' ≠ b' := mt hiff.mpr hab
    have hτ₁b_ne : τ₁ b ≠ a' := by
      have h1 : τ₁ a = a' := Equiv.swap_apply_left a a'
      intro heq
      exact hab (τ₁.injective (heq.trans h1.symm).symm)
    let τ₂ : Equiv.Perm (Fin q) := Equiv.swap (τ₁ b) b'
    refine ⟨τ₁.trans τ₂, ?_, ?_⟩
    · simp only [Equiv.trans_apply]
      have h1 : τ₁ a = a' := Equiv.swap_apply_left a a'
      rw [h1]
      exact Equiv.swap_apply_of_ne_of_ne hτ₁b_ne.symm hab'
    · simp only [Equiv.trans_apply]
      exact Equiv.swap_apply_left (τ₁ b) b'

private noncomputable def hammingIsometryOfDistEq {n q : ℕ} {x y x' y' : Fin n → Fin q}
    (hd : hammingDist x y = hammingDist x' y') :
    {Φ : (Fin n → Fin q) ≃ (Fin n → Fin q) //
      Φ x = x' ∧ Φ y = y' ∧ ∀ u v, hammingDist (Φ u) (Φ v) = hammingDist u v} := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun r ↦ x r ≠ y r
  let S' : Finset (Fin n) := Finset.univ.filter fun r ↦ x' r ≠ y' r
  have hScard : S.card = S'.card := hd
  have hSccard : Sᶜ.card = S'ᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hScard]
  let eS : {r : Fin n // r ∈ S} ≃ {r : Fin n // r ∈ S'} :=
    Fintype.equivOfCardEq (by simp [hScard])
  let eSc : {r : Fin n // r ∉ S} ≃ {r : Fin n // r ∉ S'} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm),
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm),
        Fintype.card_coe, Fintype.card_coe, hSccard])
  let σ : Fin n ≃ Fin n :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr eS eSc).trans (Equiv.sumCompl (· ∈ S')))
  have hσ_mem : ∀ r : Fin n, r ∈ S ↔ σ r ∈ S' := by
    intro r
    by_cases hr : r ∈ S
    · simp [σ, hr, (eS ⟨r, hr⟩).2]
    · simp [σ, hr, (eSc ⟨r, hr⟩).2]
  have hiff : ∀ r : Fin n, x r = y r ↔ x' (σ r) = y' (σ r) := by
    intro r
    have hm := hσ_mem r
    simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact not_iff_not.mp hm
  let π : ∀ r : Fin n, Equiv.Perm (Fin q) := fun r ↦ (pairPermOfEqOrNe _ _ _ _ (hiff r)).1
  have hπx : ∀ r : Fin n, π r (x r) = x' (σ r) := fun r ↦ (pairPermOfEqOrNe _ _ _ _ (hiff r)).2.1
  have hπy : ∀ r : Fin n, π r (y r) = y' (σ r) := fun r ↦ (pairPermOfEqOrNe _ _ _ _ (hiff r)).2.2
  let Φ : (Fin n → Fin q) ≃ (Fin n → Fin q) :=
    { toFun := fun z r' ↦ π (σ.symm r') (z (σ.symm r'))
      invFun := fun w r ↦ (π r).symm (w (σ r))
      left_inv := fun z ↦ funext fun r ↦ by simp
      right_inv := fun w ↦ funext fun r' ↦ by simp }
  refine ⟨Φ, ?_, ?_, ?_⟩
  · ext r'
    simp [Φ, hπx (σ.symm r')]
  · ext r'
    simp [Φ, hπy (σ.symm r')]
  · intro u v
    rw [hammingDist_eq_card_filter_ne, hammingDist_eq_card_filter_ne]
    refine Finset.card_bij (fun r' _ ↦ σ.symm r') (fun r' hr' ↦ ?_)
      (fun r₁ _ r₂ _ h ↦ σ.symm.injective h) (fun r hr ↦ ⟨σ r, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      change (π (σ.symm r')) (u (σ.symm r')) ≠ (π (σ.symm r')) (v (σ.symm r')) at hr'
      exact fun heq ↦ hr' (congrArg (π (σ.symm r')) heq)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      change (π (σ.symm (σ r))) (u (σ.symm (σ r))) ≠ (π (σ.symm (σ r))) (v (σ.symm (σ r)))
      simp only [Equiv.symm_apply_apply]
      exact fun heq ↦ hr ((π r).injective heq)

private lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun r : Fin n ↦ r.val < m).card = m := by
  let emb : Fin m ↪ Fin n :=
    ⟨fun j ↦ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hmap : (Finset.univ.filter fun r : Fin n ↦ r.val < m) = Finset.univ.map emb := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hmap, Finset.card_map, Finset.card_fin]

/-- For all `1 ≤ n` and `2 ≤ q`, the Hamming scheme `hammingSchemeRel n q` is an $n$-class
association scheme (`\label{defn:8}`, satisfying `\label{defn:7}`). -/
theorem isNClassAssociationScheme_hammingSchemeRel {n q : ℕ} (_hn : 1 ≤ n) (hq : 2 ≤ q) :
    IsNClassAssociationScheme n (hammingSchemeRel n q) := by
  rw [isNClassAssociationScheme_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    let u₀ : Fin n → Fin q := fun _ ↦ ⟨0, by omega⟩
    let v₀ : Fin n → Fin q := fun r ↦ if r.val < i.val then ⟨1, by omega⟩ else ⟨0, by omega⟩
    refine ⟨(u₀, v₀), ?_⟩
    rw [mem_hammingSchemeRel_iff, hammingDist_eq_card_filter_ne]
    have hfilt : (Finset.univ.filter fun r : Fin n ↦ u₀ r ≠ v₀ r) =
        Finset.univ.filter fun r : Fin n ↦ r.val < i.val := by
      ext r
      simp only [u₀, v₀, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hr
      · simp [hr, Fin.ext_iff]
      · simp [hr]
    rw [hfilt, card_filter_val_lt (Nat.lt_succ_iff.mp i.isLt)]
  · intro x y
    refine ⟨⟨hammingDist x y, Nat.lt_succ_of_le (hammingDist_le_length x y)⟩, rfl, ?_⟩
    intro i hi
    exact Fin.ext hi.symm
  · ext ⟨x, y⟩
    simp [hammingSchemeRel, hammingDist_eq_zero]
  · intro i _
    refine ⟨i, ?_⟩
    ext ⟨x, y⟩
    simp [hammingSchemeRel, hammingDist_comm]
  · intro i j k
    let u₀ : Fin n → Fin q := fun _ ↦ ⟨0, by omega⟩
    let v₀ : Fin n → Fin q := fun r ↦ if r.val < k.val then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have huv₀ : hammingDist u₀ v₀ = k.val := by
      rw [hammingDist_eq_card_filter_ne]
      have hfilt : (Finset.univ.filter fun r : Fin n ↦ u₀ r ≠ v₀ r) =
          Finset.univ.filter fun r : Fin n ↦ r.val < k.val := by
        ext r
        simp only [u₀, v₀, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hr
        · simp [hr, Fin.ext_iff]
        · simp [hr]
      rw [hfilt, card_filter_val_lt (Nat.lt_succ_iff.mp k.isLt)]
    refine ⟨(Set.toFinite {z : Fin n → Fin q |
        (u₀, z) ∈ hammingSchemeRel n q i ∧ (z, v₀) ∈ hammingSchemeRel n q j}).toFinset.card, ?_⟩
    intro x y hxy
    rw [mem_hammingSchemeRel_iff] at hxy
    obtain ⟨Φ, hΦx, hΦy, hΦdist⟩ := hammingIsometryOfDistEq (huv₀.trans hxy.symm)
    refine Finset.card_bij (fun z _ ↦ Φ.symm z) (fun z hz ↦ ?_)
      (fun _ _ _ _ h ↦ Φ.symm.injective h) (fun w hw ↦ ⟨Φ w, ?_, by simp⟩)
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_hammingSchemeRel_iff] at hz ⊢
      have hx' : u₀ = Φ.symm x := by rw [← hΦx, Φ.symm_apply_apply]
      have hy' : v₀ = Φ.symm y := by rw [← hΦy, Φ.symm_apply_apply]
      rw [hx', hy', ← hΦdist (Φ.symm x) (Φ.symm z), ← hΦdist (Φ.symm z) (Φ.symm y),
        Φ.apply_symm_apply, Φ.apply_symm_apply, Φ.apply_symm_apply]
      exact hz
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_hammingSchemeRel_iff] at hw ⊢
      rw [← hΦx, ← hΦy, hΦdist, hΦdist]
      exact hw

/-- The Hamming scheme is a symmetric binary-relation association scheme (`main.tex:338`). -/
theorem isSymmRelAssociationScheme_hammingSchemeRel {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    IsSymmRelAssociationScheme (0 : Fin (n + 1)) (hammingSchemeRel n q) := by
  refine ⟨(isNClassAssociationScheme_hammingSchemeRel hn hq).isRelAssociationScheme, fun i ↦ ?_⟩
  ext ⟨x, y⟩
  simp [hammingSchemeRel, hammingDist_comm]

/-- Adjacency matrix decomposition `A(H(n, q)^p) = ∑_{i=1}^p A_i^{(q)}` (`main.tex:397`). -/
theorem adjMatrix_hammingGraphH_graphPower {n q p : ℕ} (_hp_le : p ≤ n) :
    ((hammingGraphH n q).graphPower p).adjMatrix ℝ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val ≤ p),
        hammingBasisMatrix n q i := by
  ext u v
  rw [adjMatrix_apply, Matrix.sum_apply]
  by_cases hadj : ((hammingGraphH n q).graphPower p).Adj u v
  · simp only [hadj, ↓reduceIte, hammingBasisMatrix_apply]
    rw [graphPower_adj, edist_uniformHammingGraph, Nat.cast_le] at hadj
    have hd_pos : 1 ≤ hammingDist u v :=
      Nat.one_le_iff_ne_zero.mpr (hammingDist_ne_zero.mpr hadj.1)
    let i₀ : Fin (n + 1) := ⟨hammingDist u v, Nat.lt_succ_of_le (hammingDist_le_length u v)⟩
    have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val ≤ p) := by
      simp [i₀, hd_pos, hadj.2]
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hne
      have hval : hammingDist u v ≠ i.val := fun h ↦ hne (Fin.ext h.symm)
      simp [hval]
    · intro hnot
      exact absurd hi₀_mem hnot
  · simp only [hadj, ↓reduceIte, hammingBasisMatrix_apply]
    rw [graphPower_adj, edist_uniformHammingGraph, Nat.cast_le] at hadj
    rw [eq_comm]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hneq : hammingDist u v ≠ i.val := by
      intro hd
      apply hadj
      refine ⟨?_, hd ▸ hi.2⟩
      intro heq
      subst heq
      rw [hammingDist_self] at hd
      omega
    simp [hneq]

/-! ### 2. Kravchuk Polynomials -/

/-- **Definition 9**: The $i$-th Kravchuk polynomial
$\mathcal{K}_i(x; n, q) = \sum_{j=0}^i (-1)^j (q - 1)^{i - j} \binom{x}{j} \binom{n - x}{i - j}$
for $x \in \mathbb{R}$ and $n, q \in \mathbb{N}$. -/
noncomputable def kravchukPoly (i : ℕ) (x : ℝ) (n q : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1),
    (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (i - j) * Ring.choose x j * Ring.choose ((n : ℝ) - x) (i - j)

/-- Definitional unfolding of `kravchukPoly`. -/
theorem kravchukPoly_def (i : ℕ) (x : ℝ) (n q : ℕ) :
    kravchukPoly i x n q =
      ∑ j ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (i - j) * Ring.choose x j *
          Ring.choose ((n : ℝ) - x) (i - j) := by
  rfl

/-- Base case $\mathcal{K}_0(x; n, q) = 1$ (`main.tex:490`). -/
@[simp]
theorem kravchukPoly_zero (x : ℝ) (n q : ℕ) : kravchukPoly 0 x n q = 1 := by
  simp [kravchukPoly_def]

/-- Evaluation at $x = 0$: $\mathcal{K}_i(0; n, q) = (q - 1)^i \binom{n}{i}$ (`main.tex:401`). -/
theorem kravchukPoly_at_zero (i n q : ℕ) :
    kravchukPoly i 0 n q = ((q : ℝ) - 1) ^ i * (n.choose i : ℝ) := by
  rw [kravchukPoly_def, Finset.sum_eq_single 0]
  · simp [Ring.choose_natCast]
  · intro j _ hj0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    simp [Ring.choose_zero_succ]
  · simp

/-- Combinatorial binomial sum for `kravchukPoly i (k : ℝ) n q` whenever `k ≤ n`. -/
theorem kravchukPoly_natCast_eq_sum_choose {i k n q : ℕ} (hk : k ≤ n) :
    kravchukPoly i (k : ℝ) n q =
      ∑ j ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (i - j) * (k.choose j : ℝ) *
          ((n - k).choose (i - j) : ℝ) := by
  rw [kravchukPoly_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (n : ℝ) - (k : ℝ) = ((n - k : ℕ) : ℝ) := (Nat.cast_sub hk).symm
  rw [hsub, Ring.choose_natCast, Ring.choose_natCast]

/-- Integer-valued Kravchuk polynomial matching `TauCeti.krawtchouk`. -/
def _root_.TauCeti.krawtchouk (q n i k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (i + 1),
    (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (i - j) * (k.choose j : ℤ) * ((n - k).choose (i - j) : ℤ)

/-- Equivalence between `kravchukPoly i (k : ℝ) n q` and `TauCeti.krawtchouk q n i k` for `1 ≤ q`
and `k ≤ n`. -/
theorem kravchukPoly_natCast_eq_krawtchouk {i k n q : ℕ} (_hq : 1 ≤ q) (hk : k ≤ n) :
    kravchukPoly i (k : ℝ) n q = (TauCeti.krawtchouk q n i k : ℝ) := by
  rw [kravchukPoly_natCast_eq_sum_choose hk, TauCeti.krawtchouk]
  push_cast
  rfl

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (m : ℕ) :
    (∑ x ∈ s, f x).coeff m = ∑ x ∈ s, (f x).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih =>
    rw [Finset.sum_insert hnot, Polynomial.coeff_add, ih, Finset.sum_insert hnot]

private lemma coeff_one_add_C_mul_X_pow (c : ℝ) (m r : ℕ) :
    ((1 + Polynomial.C c * Polynomial.X) ^ m).coeff r = c ^ r * (m.choose r : ℝ) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, mul_pow, ← Polynomial.C_pow]
  rw [poly_coeff_sum]
  have hterm : ∀ s ∈ Finset.range (m + 1),
      (Polynomial.C (c ^ s) * Polynomial.X ^ s * (m.choose s : Polynomial ℝ)).coeff r =
        if r = s then c ^ s * (m.choose s : ℝ) else 0 := by
    intro s _
    rw [mul_assoc, mul_comm (Polynomial.X ^ s), ← mul_assoc, ← Polynomial.C_eq_natCast,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hrm : r ≤ m
  · rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrm)) hnot
  · have hlt : m < r := Nat.lt_of_not_ge hrm
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hne : r ≠ s := by omega
    simp [hne]

private lemma coeff_generating_eq_kravchukPoly {i k n q : ℕ} (_hq : 1 ≤ q) (hk : k ≤ n) :
    (((1 + Polynomial.C ((q : ℝ) - 1) * Polynomial.X) ^ (n - k) *
      (1 - Polynomial.X) ^ k : Polynomial ℝ).coeff i) =
      kravchukPoly i (k : ℝ) n q := by
  rw [kravchukPoly_natCast_eq_sum_choose hk, Polynomial.coeff_mul]
  have hQ : (1 - Polynomial.X : Polynomial ℝ) = 1 + Polynomial.C (-1 : ℝ) * Polynomial.X := by
    simp [sub_eq_add_neg]
  refine Finset.sum_bij (fun pq _ ↦ pq.2)
    (fun pq hpq ↦ by
      have h := Finset.mem_antidiagonal.mp hpq
      exact Finset.mem_range.mpr (by omega))
    (fun pq₁ hpq₁ pq₂ hpq₂ h2 ↦ by
      have h1 := Finset.mem_antidiagonal.mp hpq₁
      have h2' := Finset.mem_antidiagonal.mp hpq₂
      exact Prod.ext (by omega) h2)
    (fun j hj ↦ ⟨(i - j, j), Finset.mem_antidiagonal.mpr
      (Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))), rfl⟩)
    (fun pq hpq ↦ ?_)
  have h := Finset.mem_antidiagonal.mp hpq
  rw [show pq.1 = i - pq.2 by omega, hQ,
    coeff_one_add_C_mul_X_pow ((q : ℝ) - 1) (n - k) (i - pq.2),
    coeff_one_add_C_mul_X_pow (-1 : ℝ) k pq.2]
  ring

/-! ### 3. Spectrum and Hoffman Bound for $H(n, q)^p$ -/

section HammingSpectrum

open scoped Matrix

private def hammingFactor (q : ℕ) (c y : Fin q) : ℝ :=
  if c.val = 0 then 1 else if y.val = 0 then 1 else if y = c then -1 else 0

/-- Real tensor-character mode on `Fin n → Fin q` indexed by `a : Fin n → Fin q`. -/
def hammingMode (n q : ℕ) (a x : Fin n → Fin q) : ℝ :=
  ∏ r : Fin n, hammingFactor q (a r) (x r)

/-- Number of nonzero coordinates (Hamming weight) of `a : Fin n → Fin q`. -/
def hammingWeight {n q : ℕ} (a : Fin n → Fin q) : ℕ :=
  (Finset.univ.filter fun r : Fin n ↦ (a r).val ≠ 0).card

private lemma hammingMode_ne_zero {n q : ℕ} (hq : 2 ≤ q) (a : Fin n → Fin q) :
    hammingMode n q a ≠ 0 := by
  let x₀ : Fin n → Fin q := fun _ ↦ ⟨0, by omega⟩
  intro h0
  have hx₀ : hammingMode n q a x₀ = 1 := by
    dsimp only [hammingMode, x₀]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    simp [hammingFactor]
  have h1 := congr_fun h0 x₀
  rw [hx₀] at h1
  norm_num at h1

private lemma sum_hammingFactor_poly {q : ℕ} (hq : 2 ≤ q) (c x : Fin q) :
    (∑ y : Fin q,
      (if x = y then (1 : Polynomial ℝ) else Polynomial.X) *
        Polynomial.C (hammingFactor q c y)) =
      Polynomial.C (hammingFactor q c x) *
        (if c.val = 0 then 1 + Polynomial.C ((q : ℝ) - 1) * Polynomial.X
         else 1 - Polynomial.X) := by
  by_cases hc0 : c.val = 0
  · simp only [hammingFactor, hc0, ↓reduceIte, map_one, mul_one, one_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have herase : (Finset.univ.erase x).card = q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]
    have hsum : (∑ y ∈ Finset.univ.erase x,
        (if x = y then (1 : Polynomial ℝ) else Polynomial.X)) =
        Polynomial.C ((q : ℝ) - 1) * Polynomial.X := by
      have hconst : ∀ y ∈ Finset.univ.erase x,
          (if x = y then (1 : Polynomial ℝ) else Polynomial.X) = Polynomial.X := by
        intro y hy
        have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        simp [hxy]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, herase, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      simp [Polynomial.C_sub]
    simp [hsum]
  · have hsum_zero : ∑ y : Fin q, hammingFactor q c y = 0 := by
      let z0 : Fin q := ⟨0, by omega⟩
      have hcz0 : c ≠ z0 := fun h ↦ hc0 (by simpa [z0] using congrArg Fin.val h)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hcz0, Finset.mem_univ c⟩)]
      have hz0 : hammingFactor q c z0 = 1 := by simp [hammingFactor, hc0, z0]
      have hc : hammingFactor q c c = -1 := by simp [hammingFactor, hc0]
      have hrest : ∀ y ∈ (Finset.univ.erase z0).erase c, hammingFactor q c y = 0 := by
        intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hyc, hyz0⟩
        have hy0 : y.val ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hyz0) (Fin.ext h)
        simp [hammingFactor, hc0, hy0, hyc]
      rw [hz0, hc, Finset.sum_eq_zero hrest]
      ring
    simp only [hc0, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    simp only [↓reduceIte, one_mul]
    have herase_eq : (∑ y ∈ Finset.univ.erase x,
        (if x = y then (1 : Polynomial ℝ) else Polynomial.X) *
          Polynomial.C (hammingFactor q c y)) =
        Polynomial.X * Polynomial.C (-hammingFactor q c x) := by
      have hconst : ∀ y ∈ Finset.univ.erase x,
          (if x = y then (1 : Polynomial ℝ) else Polynomial.X) *
            Polynomial.C (hammingFactor q c y) =
          Polynomial.X * Polynomial.C (hammingFactor q c y) := by
        intro y hy
        have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        simp [hxy]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, ← map_sum]
      have hsub : ∑ y ∈ Finset.univ.erase x, hammingFactor q c y = -hammingFactor q c x := by
        have htot := Finset.add_sum_erase Finset.univ (hammingFactor q c) (Finset.mem_univ x)
        linarith
      rw [hsub]
    rw [herase_eq, map_neg]
    ring

/-- **Simultaneous Diagonalization of Hamming Basis Matrices**: each basis
matrix `hammingBasisMatrix n q i` acts on `hammingMode n q a` with eigenvalue
`kravchukPoly i.val (hammingWeight a) n q`. -/
theorem hammingBasisMatrix_mulVec_hammingMode {n q : ℕ} (hq : 2 ≤ q) (i : Fin (n + 1))
    (a : Fin n → Fin q) :
    (hammingBasisMatrix n q i) *ᵥ (hammingMode n q a) =
      kravchukPoly i.val (hammingWeight a : ℝ) n q • hammingMode n q a := by
  ext x
  simp only [Pi.smul_apply, smul_eq_mul]
  have hwt_le : hammingWeight a ≤ n := by
    simpa [hammingWeight] using Finset.card_le_univ (Finset.univ.filter fun r : Fin n ↦
      (a r).val ≠ 0)
  rw [← coeff_generating_eq_kravchukPoly (by omega : 1 ≤ q) hwt_le]
  have hgen : (∑ y : Fin n → Fin q,
      Polynomial.X ^ (hammingDist x y) * Polynomial.C (hammingMode n q a y)) =
      Polynomial.C (hammingMode n q a x) *
        ((1 + Polynomial.C ((q : ℝ) - 1) * Polynomial.X) ^ (n - hammingWeight a) *
          (1 - Polynomial.X) ^ (hammingWeight a)) := by
    have hterm : ∀ y : Fin n → Fin q,
        Polynomial.X ^ (hammingDist x y) * Polynomial.C (hammingMode n q a y) =
          ∏ r : Fin n, ((if x r = y r then (1 : Polynomial ℝ) else Polynomial.X) *
            Polynomial.C (hammingFactor q (a r) (y r))) := by
      intro y
      rw [Finset.prod_mul_distrib]
      congr 1
      · rw [hammingDist_eq_card_filter_ne]
        have hpow : (∏ r : Fin n, if x r = y r then (1 : Polynomial ℝ) else Polynomial.X) =
            ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ x r ≠ y r), Polynomial.X := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin n ↦ x r ≠ y r)]
          have h1 : (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ x r ≠ y r),
              if x r = y r then (1 : Polynomial ℝ) else Polynomial.X) =
              ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ x r ≠ y r), Polynomial.X := by
            refine Finset.prod_congr rfl fun r hr ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp [hr]
          have h2 : (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ x r ≠ y r),
              if x r = y r then (1 : Polynomial ℝ) else Polynomial.X) = 1 := by
            refine Finset.prod_eq_one fun r hr ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
            simp [hr]
          rw [h1, h2, mul_one]
        rw [hpow, Finset.prod_const]
      · simp [hammingMode, map_prod]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun r c ↦
      (if x r = c then (1 : Polynomial ℝ) else Polynomial.X) *
        Polynomial.C (hammingFactor q (a r) c))]
    simp_rw [sum_hammingFactor_poly hq _ (x _)]
    rw [Finset.prod_mul_distrib]
    congr 1
    · simp [hammingMode, map_prod]
    · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun r : Fin n ↦ (a r).val ≠ 0)]
      have h1 : (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ (a r).val ≠ 0),
          if (a r).val = 0 then 1 + Polynomial.C ((q : ℝ) - 1) * Polynomial.X
          else 1 - Polynomial.X) = (1 - Polynomial.X) ^ (hammingWeight a) := by
        have hc : ∀ r ∈ Finset.univ.filter (fun r : Fin n ↦ (a r).val ≠ 0),
            (if (a r).val = 0 then 1 + Polynomial.C ((q : ℝ) - 1) * Polynomial.X
             else 1 - Polynomial.X) = 1 - Polynomial.X := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp [hr]
        rw [Finset.prod_congr rfl hc, Finset.prod_const]
        rfl
      have h2 : (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ (a r).val ≠ 0),
          if (a r).val = 0 then 1 + Polynomial.C ((q : ℝ) - 1) * Polynomial.X
          else 1 - Polynomial.X) =
          (1 + Polynomial.C ((q : ℝ) - 1) * Polynomial.X) ^ (n - hammingWeight a) := by
        have hc : ∀ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ (a r).val ≠ 0),
            (if (a r).val = 0 then 1 + Polynomial.C ((q : ℝ) - 1) * Polynomial.X
             else 1 - Polynomial.X) = 1 + Polynomial.C ((q : ℝ) - 1) * Polynomial.X := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
          simp [hr]
        have hcard : (Finset.univ.filter (fun r : Fin n ↦ ¬ (a r).val ≠ 0)).card =
            n - hammingWeight a := by
          have hcompl : (Finset.univ.filter fun r : Fin n ↦ ¬ (a r).val ≠ 0) =
              (Finset.univ.filter fun r : Fin n ↦ (a r).val ≠ 0)ᶜ := by
            ext r
            simp
          rw [hcompl, Finset.card_compl, Fintype.card_fin]
          rfl
        rw [Finset.prod_congr rfl hc, Finset.prod_const, hcard]
      rw [h1, h2, mul_comm]
  have hcoeff := congrArg (fun P : Polynomial ℝ ↦ P.coeff i.val) hgen
  rw [poly_coeff_sum, Polynomial.coeff_C_mul] at hcoeff
  have hlhs : (∑ y : Fin n → Fin q,
      (Polynomial.X ^ hammingDist x y * Polynomial.C (hammingMode n q a y)).coeff i.val) =
      ((hammingBasisMatrix n q i) *ᵥ (hammingMode n q a)) x := by
    simp only [Matrix.mulVec, dotProduct, hammingBasisMatrix_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mul_comm (Polynomial.X ^ _), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hd : i.val = hammingDist x y
    · simp [hd]
    · have hd' : hammingDist x y ≠ i.val := Ne.symm hd
      simp [hd, hd']
  rw [← hlhs, hcoeff, mul_comm]

private lemma indicator_one_coord {q : ℕ} (hq : 2 ≤ q) (y₀ y : Fin q) :
    (if y = y₀ then (1 : ℝ) else 0) =
      ∑ c : Fin q,
        ((1 / (q : ℝ)) + if y₀.val ≠ 0 ∧ c = y₀ then (-1 : ℝ) else 0) * hammingFactor q c y := by
  let z0 : Fin q := ⟨0, by omega⟩
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hsum_all : ∑ c : Fin q, hammingFactor q c y = if y.val = 0 then (q : ℝ) else 0 := by
    by_cases hy0 : y.val = 0
    · simp only [hy0, ↓reduceIte]
      have hall : ∀ c : Fin q, hammingFactor q c y = 1 := fun c ↦ by
        simp [hammingFactor, hy0]
      simp [hall]
    · simp only [hy0, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨fun h ↦ hy0 (by simpa [z0] using congrArg Fin.val h),
            Finset.mem_univ y⟩)]
      have h1 : hammingFactor q z0 y = 1 := by simp [hammingFactor, z0]
      have h2 : hammingFactor q y y = -1 := by simp [hammingFactor, hy0]
      have h3 : ∀ c ∈ (Finset.univ.erase z0).erase y, hammingFactor q c y = 0 := by
        intro c hc
        rcases Finset.mem_erase.mp hc with ⟨hcy, hcz0⟩
        have hc0 : c.val ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hcz0) (Fin.ext h)
        simp [hammingFactor, hc0, hy0, Ne.symm hcy]
      rw [h1, h2, Finset.sum_eq_zero h3]
      ring
  by_cases hy₀0 : y₀.val = 0
  · simp only [hy₀0, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero,
      ← Finset.mul_sum, hsum_all]
    by_cases hy0 : y.val = 0
    · have hy : y = y₀ := Fin.ext (hy0.trans hy₀0.symm)
      subst hy
      simp only [hy₀0, ↓reduceIte]
      field_simp
    · have hy : y ≠ y₀ := fun h ↦ hy0 (h ▸ hy₀0)
      simp [hy, hy0]
  · have hsplit : (∑ c : Fin q,
        ((1 / (q : ℝ)) + (if y₀.val ≠ 0 ∧ c = y₀ then (-1 : ℝ) else 0)) *
          hammingFactor q c y) =
        (1 / (q : ℝ)) * (∑ c : Fin q, hammingFactor q c y) - hammingFactor q y₀ y := by
      have hadd : ∀ c : Fin q,
          ((1 / (q : ℝ)) + (if y₀.val ≠ 0 ∧ c = y₀ then (-1 : ℝ) else 0)) *
            hammingFactor q c y =
          (1 / (q : ℝ)) * hammingFactor q c y +
            (if c = y₀ then -hammingFactor q y₀ y else 0) := by
        intro c
        by_cases hc : c = y₀
        · subst hc
          simp [hy₀0]
          ring
        · simp [hc]
      simp_rw [hadd, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsplit, hsum_all]
    by_cases hy0 : y.val = 0
    · have hy : y ≠ y₀ := fun h ↦ hy₀0 (h ▸ hy0)
      have hf : hammingFactor q y₀ y = 1 := by simp [hammingFactor, hy₀0, hy0]
      simp only [hy, hy0, ↓reduceIte, hf]
      field_simp
      ring
    · simp only [hy0, ↓reduceIte, mul_zero, zero_sub]
      by_cases hy : y = y₀
      · subst hy
        simp [hammingFactor, hy₀0]
      · simp [hammingFactor, hy₀0, hy0, hy]

private lemma span_hammingMode_eq_top {n q : ℕ} (hq : 2 ≤ q) :
    Submodule.span ℝ (Set.range (hammingMode n q)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  let coeff1 (y₀ c : Fin q) : ℝ :=
    (1 / (q : ℝ)) + if y₀.val ≠ 0 ∧ c = y₀ then (-1 : ℝ) else 0
  have hind1 : ∀ y₀ y : Fin q,
      (if y = y₀ then (1 : ℝ) else 0) = ∑ c : Fin q, coeff1 y₀ c * hammingFactor q c y :=
    indicator_one_coord hq
  have hdelta : ∀ x₀ : Fin n → Fin q,
      (fun x : Fin n → Fin q ↦ if x = x₀ then (1 : ℝ) else 0) =
        ∑ a : Fin n → Fin q, (∏ r : Fin n, coeff1 (x₀ r) (a r)) • hammingMode n q a := by
    intro x₀
    ext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hammingMode, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun r c ↦ coeff1 (x₀ r) c * hammingFactor q c (x r))]
    simp_rw [← hind1]
    by_cases hx : x = x₀
    · subst hx
      simp
    · simp only [hx, ↓reduceIte]
      obtain ⟨r₀, hr₀⟩ : ∃ r, x r ≠ x₀ r := Function.ne_iff.mp hx
      exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])).symm
  have hf_eq : f = ∑ x₀ : Fin n → Fin q,
      f x₀ • (fun x : Fin n → Fin q ↦ if x = x₀ then (1 : ℝ) else 0) := by
    ext x
    rw [Finset.sum_apply]
    simp [Pi.smul_apply]
  rw [hf_eq]
  refine sum_mem fun x₀ _ ↦ Submodule.smul_mem _ _ ?_
  rw [hdelta x₀]
  exact sum_mem fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Eigenvalue $\lambda_k = \sum_{i=1}^p \mathcal{K}_i(k; n, q)$ of $A(H(n, q)^p)$ on the $k$-th
eigenspace. -/
noncomputable def hammingPowerEigenvalue (n q p k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 p, kravchukPoly i (k : ℝ) n q

private lemma hammingGraphH_graphPower_mulVec_hammingMode {n q p : ℕ} (hq : 2 ≤ q) (hp_le : p ≤ n)
    (a : Fin n → Fin q) :
    (((hammingGraphH n q).graphPower p).adjMatrix ℝ) *ᵥ (hammingMode n q a) =
      hammingPowerEigenvalue n q p (hammingWeight a) • hammingMode n q a := by
  rw [adjMatrix_hammingGraphH_graphPower hp_le]
  ext x
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  simp only [hammingBasisMatrix_mulVec_hammingMode hq, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_mul]
  congr 1
  dsimp only [hammingPowerEigenvalue]
  refine Finset.sum_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_Icc.mpr hi
  · rcases Finset.mem_Icc.mp hm with ⟨hm1, hmp⟩
    exact ⟨⟨m, Nat.lt_succ_of_le (hmp.trans hp_le)⟩, by simp [hm1, hmp], rfl⟩

/-- **Lemma 3.1**: For all `1 ≤ n`, `2 ≤ q`, and `1 ≤ p ≤ n`:
(1) the maximum eigenvalue of `((hammingGraphH n q).graphPower p).adjMatrix ℝ` equals
    `∑ i ∈ Icc 1 p, ((q : ℝ) - 1) ^ i * (n.choose i : ℝ)`;
(2) `Set.range ((hammingGraphH n q).graphPower p).adjEigenvalues` equals the union of
    `{∑ i ∈ Icc 1 p, ((q : ℝ) - 1) ^ i * (n.choose i : ℝ)}` and
    `{∑ i ∈ Icc 1 p, kravchukPoly i (k : ℝ) n q | 1 ≤ k ≤ n}`;
(3) the minimum eigenvalue coincides with the minimum over `1 ≤ k ≤ n` of
    `∑ i ∈ Icc 1 p, kravchukPoly i (k : ℝ) n q` and is strictly negative. -/
theorem hamming_power_spectrum {n q p : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) (hp1 : 1 ≤ p)
    (hp_le : p ≤ n) :
    have hcard : 0 < Fintype.card (Fin n → Fin q) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact pow_pos (by omega) n
    ((hammingGraphH n q).graphPower p).adjEigenvalues ⟨0, hcard⟩ =
        ∑ i ∈ Finset.Icc 1 p, ((q : ℝ) - 1) ^ i * (n.choose i : ℝ) ∧
      Set.range ((hammingGraphH n q).graphPower p).adjEigenvalues =
        {∑ i ∈ Finset.Icc 1 p, ((q : ℝ) - 1) ^ i * (n.choose i : ℝ)} ∪
          ((fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 p, kravchukPoly i (k : ℝ) n q) ''
            (Set.Icc 1 n)) ∧
      ((hammingGraphH n q).graphPower p).adjEigenvalues
          ⟨Fintype.card (Fin n → Fin q) - 1, Nat.sub_lt hcard Nat.one_pos⟩ =
        (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn)
          (fun k ↦ ∑ i ∈ Finset.Icc 1 p, kravchukPoly i (k : ℝ) n q) ∧
      ((hammingGraphH n q).graphPower p).adjEigenvalues
          ⟨Fintype.card (Fin n → Fin q) - 1, Nat.sub_lt hcard Nat.one_pos⟩ < 0 := by
  let x₀ : Fin n → Fin q := fun _ ↦ ⟨0, by omega⟩
  have : Nonempty (Fin n → Fin q) := ⟨x₀⟩
  let G := (hammingGraphH n q).graphPower p
  have hG_ne_bot : G ≠ ⊥ := by
    let y₀ : Fin n → Fin q := Function.update x₀ ⟨0, hn⟩ ⟨1, by omega⟩
    intro hbot
    have hadj : G.Adj x₀ y₀ := by
      rw [graphPower_adj, edist_uniformHammingGraph, Nat.cast_le]
      have hne : x₀ ≠ y₀ := fun h ↦ by
        have := congr_fun h ⟨0, hn⟩
        simp [x₀, y₀] at this
      have hd : hammingDist x₀ y₀ = 1 :=
        (hammingGraphH_adj_iff x₀ y₀).mp (adj_uniformHammingGraph_update x₀ ⟨0, hn⟩
          (by simp [x₀, Fin.ext_iff]))
      exact ⟨hne, hd ▸ hp1⟩
    rw [hbot] at hadj
    exact hadj
  have hrange : Set.range G.adjEigenvalues =
      (hammingPowerEigenvalue n q p) '' (Finset.range (n + 1) : Set ℕ) := by
    refine range_adjEigenvalues_eq_of_eigenvectors_and_aeval G (Finset.range (n + 1))
      (hammingPowerEigenvalue n q p) ?_ ?_
    · intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      let a_k : Fin n → Fin q := fun r ↦ if r.val < k then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hwt : hammingWeight a_k = k := by
        dsimp only [hammingWeight, a_k]
        have hfilt : (Finset.univ.filter fun r : Fin n ↦
            (if r.val < k then (⟨1, by omega⟩ : Fin q) else ⟨0, by omega⟩).val ≠ 0) =
            Finset.univ.filter fun r : Fin n ↦ r.val < k := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hr <;> simp [hr]
        rw [hfilt, card_filter_val_lt hk_le]
      refine ⟨hammingMode n q a_k, hammingMode_ne_zero hq a_k, ?_⟩
      simpa [G, hwt] using hammingGraphH_graphPower_mulVec_hammingMode hq hp_le a_k
    · let P : Polynomial ℝ :=
        ∏ k ∈ Finset.range (n + 1),
          (Polynomial.X - Polynomial.C (hammingPowerEigenvalue n q p k))
      have hann_mode : ∀ a : Fin n → Fin q, (Polynomial.aeval (G.adjMatrix ℝ) P) *ᵥ
          (hammingMode n q a) = 0 := by
        intro a
        have hmul := hammingGraphH_graphPower_mulVec_hammingMode hq hp_le a
        have hev := aeval_mulVec_of_mulVec_eq_smul (G.adjMatrix ℝ) hmul P
        have hwt_mem : hammingWeight a ∈ Finset.range (n + 1) := by
          rw [Finset.mem_range, Nat.lt_succ_iff]
          simpa [hammingWeight] using Finset.card_le_univ
            (Finset.univ.filter fun r : Fin n ↦ (a r).val ≠ 0)
        have hp0 : P.eval (hammingPowerEigenvalue n q p (hammingWeight a)) = 0 := by
          dsimp only [P]
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hwt_mem (by simp)
        rw [hev, hp0, zero_smul]
      have hann_all : ∀ v : (Fin n → Fin q) → ℝ,
          (Polynomial.aeval (G.adjMatrix ℝ) P) *ᵥ v = 0 := by
        intro v
        have hv_mem : v ∈ Submodule.span ℝ (Set.range (hammingMode n q)) := by
          rw [span_hammingMode_eq_top hq]
          trivial
        refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
          (fun u w _ _ hu hw ↦ by rw [Matrix.mulVec_add, hu, hw, add_zero])
          (fun c u _ hu ↦ by rw [Matrix.mulVec_smul, hu, smul_zero]) hv_mem
        rcases hw with ⟨a, rfl⟩
        exact hann_mode a
      ext u v
      have hcol := congr_fun (hann_all (Pi.single v 1)) u
      simpa [Matrix.mulVec_single_one] using hcol
  have hlam0_eq : hammingPowerEigenvalue n q p 0 =
      ∑ i ∈ Finset.Icc 1 p, ((q : ℝ) - 1) ^ i * (n.choose i : ℝ) := by
    dsimp only [hammingPowerEigenvalue]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa using kravchukPoly_at_zero i n q
  have hrange_split : Set.range G.adjEigenvalues =
      {∑ i ∈ Finset.Icc 1 p, ((q : ℝ) - 1) ^ i * (n.choose i : ℝ)} ∪
        ((fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 p, kravchukPoly i (k : ℝ) n q) '' Set.Icc 1 n) := by
    rw [hrange]
    ext θ
    simp only [Finset.coe_range, Set.mem_image, Set.mem_Iio, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases hk0 : k = 0
      · subst hk0
        exact Or.inl hlam0_eq
      · exact Or.inr ⟨k, ⟨Nat.one_le_iff_ne_zero.mpr hk0, Nat.lt_succ_iff.mp hk⟩, rfl⟩
    · rintro (rfl | ⟨k, ⟨hk1, hkn⟩, rfl⟩)
      · exact ⟨0, Nat.succ_pos n, hlam0_eq⟩
      · exact ⟨k, Nat.lt_succ_of_le hkn, rfl⟩
  have hmax_le : ∀ idx : Fin (Fintype.card (Fin n → Fin q)),
      G.adjEigenvalues idx ≤ hammingPowerEigenvalue n q p 0 := by
    intro idx
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n → Fin q)))
    let j := e idx
    have hj_eig : G.isHermitian_adjMatrix_real.eigenvalues j = G.adjEigenvalues idx := by
      rw [G.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e.symm_apply_apply]
    let u : (Fin n → Fin q) → ℝ := ⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis j)
    have hu_ne : ∃ w, u w ≠ 0 := by
      by_contra! hall
      have h0 : u = 0 := funext hall
      apply G.isHermitian_adjMatrix_real.eigenvectorBasis.orthonormal.ne_zero j
      ext w
      exact congr_fun h0 w
    obtain ⟨w₀, -, hw₀_max⟩ := Finset.exists_max_image Finset.univ (fun w ↦ |u w|)
      ⟨x₀, Finset.mem_univ x₀⟩
    have hw₀_pos : 0 < |u w₀| := by
      obtain ⟨w₁, hw₁⟩ := hu_ne
      exact lt_of_lt_of_le (abs_pos.mpr hw₁) (hw₀_max w₁ (Finset.mem_univ w₁))
    have hmul := congr_fun (G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis j) w₀
    rw [hj_eig, Pi.smul_apply, smul_eq_mul] at hmul
    have hrow_sum : ∑ w : Fin n → Fin q, G.adjMatrix ℝ w₀ w = hammingPowerEigenvalue n q p 0 := by
      have h1 := congr_fun (hammingGraphH_graphPower_mulVec_hammingMode hq hp_le
        (fun _ ↦ ⟨0, by omega⟩)) w₀
      have hmode0 : hammingMode n q (fun _ ↦ ⟨0, by omega⟩) = fun _ ↦ 1 := by
        ext w
        simp [hammingMode, hammingFactor]
      have hwt0 : hammingWeight (fun _ : Fin n ↦ (⟨0, by omega⟩ : Fin q)) = 0 := by
        simp [hammingWeight]
      rw [hmode0, hwt0] at h1
      change (G.adjMatrix ℝ *ᵥ fun _ ↦ 1) w₀ = (hammingPowerEigenvalue n q p 0 • fun _ ↦ 1) w₀ at h1
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at h1
      exact h1
    have habs_le : G.adjEigenvalues idx * |u w₀| ≤ hammingPowerEigenvalue n q p 0 * |u w₀| := by
      calc G.adjEigenvalues idx * |u w₀|
          ≤ |G.adjEigenvalues idx * u w₀| := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
        _ = |∑ w : Fin n → Fin q, G.adjMatrix ℝ w₀ w * u w| := by
            rw [← hmul]
            rfl
        _ ≤ ∑ w : Fin n → Fin q, |G.adjMatrix ℝ w₀ w * u w| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ w : Fin n → Fin q, G.adjMatrix ℝ w₀ w * |u w₀| := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            have hnonneg : 0 ≤ G.adjMatrix ℝ w₀ w := by
              rw [adjMatrix_apply]
              split_ifs <;> norm_num
            rw [abs_mul, abs_of_nonneg hnonneg]
            exact mul_le_mul_of_nonneg_left (hw₀_max w (Finset.mem_univ w)) hnonneg
        _ = hammingPowerEigenvalue n q p 0 * |u w₀| := by
            rw [← Finset.sum_mul, hrow_sum]
    exact le_of_mul_le_mul_right habs_le hw₀_pos
  have hmax_eq : maxAdjEigenvalue G =
      ∑ i ∈ Finset.Icc 1 p, ((q : ℝ) - 1) ^ i * (n.choose i : ℝ) := by
    have hmem : hammingPowerEigenvalue n q p 0 ∈ Set.range G.adjEigenvalues := by
      rw [hrange]
      exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩
    obtain ⟨idx₀, hidx₀⟩ := hmem
    have hle1 : maxAdjEigenvalue G ≤ hammingPowerEigenvalue n q p 0 :=
      hmax_le ⟨0, Fintype.card_pos⟩
    have hle2 : hammingPowerEigenvalue n q p 0 ≤ maxAdjEigenvalue G :=
      hidx₀ ▸ adjEigenvalues_le_maxAdjEigenvalue G idx₀
    linarith
  have hmin_neg : minAdjEigenvalue G < 0 :=
    (minAdjEigenvalue_lt_zero_and_pos_maxAdjEigenvalue hG_ne_bot).1
  have hlam0_pos : 0 < ∑ i ∈ Finset.Icc 1 p, ((q : ℝ) - 1) ^ i * (n.choose i : ℝ) := by
    rw [← hmax_eq]
    exact (minAdjEigenvalue_lt_zero_and_pos_maxAdjEigenvalue hG_ne_bot).2
  have hmin_eq : minAdjEigenvalue G =
      (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn)
        (fun k ↦ ∑ i ∈ Finset.Icc 1 p, kravchukPoly i (k : ℝ) n q) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro k hk
      have hmem : (∑ i ∈ Finset.Icc 1 p, kravchukPoly i (k : ℝ) n q) ∈
          Set.range G.adjEigenvalues := by
        rw [hrange_split]
        exact Or.inr ⟨k, Finset.coe_Icc 1 n ▸ Finset.mem_coe.mpr hk, rfl⟩
      obtain ⟨idx, hidx⟩ := hmem
      exact hidx ▸ minAdjEigenvalue_le_adjEigenvalues G idx
    · have hmem : minAdjEigenvalue G ∈ Set.range G.adjEigenvalues := minAdjEigenvalue_mem_range G
      rw [hrange_split] at hmem
      rcases hmem with h0 | ⟨k, hk, hk_eq⟩
      · rw [Set.mem_singleton_iff] at h0
        linarith
      · rw [← hk_eq]
        exact Finset.inf'_le _ (Finset.mem_Icc.mpr hk)
  exact ⟨hmax_eq, hrange_split, hmin_eq, hmin_neg⟩

/-- **Theorem 3.3**: Closed-form Hoffman chromatic lower bound for the Hamming
graph power $H(n, q)^p$ (`1 ≤ n`, `2 ≤ q`, `1 ≤ p ≤ n`). -/
theorem hamming_power_hoffman_bound {n q p : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) (hp1 : 1 ≤ p)
    (hp_le : p ≤ n) :
    1 + (∑ i ∈ Finset.Icc 1 p, ((q : ℝ) - 1) ^ i * (n.choose i : ℝ)) /
        (-(Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn)
          (fun k ↦ ∑ i ∈ Finset.Icc 1 p, kravchukPoly i (k : ℝ) n q)) ≤
      (((hammingGraphH n q).graphPower p).chromaticNumber.toNat : ℝ) := by
  let x₀ : Fin n → Fin q := fun _ ↦ ⟨0, by omega⟩
  have : Nonempty (Fin n → Fin q) := ⟨x₀⟩
  have hG_ne_bot : (hammingGraphH n q).graphPower p ≠ ⊥ := by
    let y₀ : Fin n → Fin q := Function.update x₀ ⟨0, hn⟩ ⟨1, by omega⟩
    intro hbot
    have hadj : ((hammingGraphH n q).graphPower p).Adj x₀ y₀ := by
      rw [graphPower_adj, edist_uniformHammingGraph, Nat.cast_le]
      have hne : x₀ ≠ y₀ := fun h ↦ by
        have := congr_fun h ⟨0, hn⟩
        simp [x₀, y₀] at this
      have hd : hammingDist x₀ y₀ = 1 :=
        (hammingGraphH_adj_iff x₀ y₀).mp (adj_uniformHammingGraph_update x₀ ⟨0, hn⟩
          (by simp [x₀, Fin.ext_iff]))
      exact ⟨hne, hd ▸ hp1⟩
    rw [hbot] at hadj
    exact hadj
  obtain ⟨hmax, -, hmin, -⟩ := hamming_power_spectrum hn hq hp1 hp_le
  have hhoff := (hoffman_chromatic_bound hG_ne_bot).1
  rw [maxAdjEigenvalue_def, minAdjEigenvalue_def] at hhoff
  rwa [hmax, hmin] at hhoff

end HammingSpectrum

/-! ### 4. Kravchuk Recurrence Relations -/

private lemma ring_choose_mul_succ (z : ℝ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * Ring.choose z (m + 1) = (z - (m : ℝ)) * Ring.choose z m := by
  have h := Ring.choose_smul_choose z (n := m + 1) (k := m) (Nat.le_succ m)
  simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] at h
  linarith

private lemma ring_choose_succ_abs (z : ℝ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * Ring.choose z (m + 1) = z * Ring.choose (z - 1) m := by
  have h := Ring.choose_smul_choose z (n := m + 1) (k := 1) (Nat.succ_le_succ (Nat.zero_le m))
  simp only [Nat.choose_one_right, Nat.add_sub_cancel, Ring.choose_one_right, nsmul_eq_mul,
    Nat.cast_one] at h
  exact h

/-- **Lemma 3.4(i)**: Recurrence relation at $x = 0$:
$\mathcal{K}_i(0; n, q) = \frac{(n - i + 1)(q - 1)}{i} \cdot \mathcal{K}_{i - 1}(0; n, q)$ for all
`1 ≤ i ≤ p`. -/
theorem kravchukPoly_recurrence_zero {n q p i : ℕ} (hi : 1 ≤ i) (_hip : i ≤ p) :
    kravchukPoly i 0 n q =
      (((n : ℝ) - (i : ℝ) + 1) * ((q : ℝ) - 1) / (i : ℝ)) * kravchukPoly (i - 1) 0 n q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hi0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [kravchukPoly_at_zero, kravchukPoly_at_zero, ← Ring.choose_natCast,
    ← Ring.choose_natCast]
  have habs := ring_choose_mul_succ (n : ℝ) m
  rw [div_mul_eq_mul_div, eq_div_iff hi0]
  calc ((q : ℝ) - 1) ^ (m + 1) * Ring.choose (n : ℝ) (m + 1) * ((m + 1 : ℕ) : ℝ)
      = ((q : ℝ) - 1) ^ m * ((q : ℝ) - 1) * (((m + 1 : ℕ) : ℝ) * Ring.choose (n : ℝ) (m + 1)) := by
        ring
    _ = ((q : ℝ) - 1) ^ m * ((q : ℝ) - 1) * (((n : ℝ) - (m : ℝ)) * Ring.choose (n : ℝ) m) := by
        rw [habs]
    _ = ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) * ((q : ℝ) - 1) *
          (((q : ℝ) - 1) ^ m * Ring.choose (n : ℝ) m) := by
        push_cast
        ring

/-- **Lemma 3.4(ii)**: Two-term recurrence relation for Kravchuk polynomials:
$\mathcal{K}_i(k; n, q) = \frac{(n - k - i + 1)(q - 1)}{i} \mathcal{K}_{i-1}(k; n, q)
- \frac{k}{i} \mathcal{K}_{i-1}(k - 1; n, q)$ for all `1 ≤ i ≤ p` and `1 ≤ k`. -/
theorem kravchukPoly_recurrence_pos {n q p i k : ℕ} (hi : 1 ≤ i) (_hip : i ≤ p) (hk : 1 ≤ k) :
    kravchukPoly i (k : ℝ) n q =
      (((n : ℝ) - (k : ℝ) - (i : ℝ) + 1) * ((q : ℝ) - 1) / (i : ℝ)) *
          kravchukPoly (i - 1) (k : ℝ) n q -
        ((k : ℝ) / (i : ℝ)) * kravchukPoly (i - 1) ((k - 1 : ℕ) : ℝ) n q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  suffices hmul : ((m + 1 : ℕ) : ℝ) * kravchukPoly (m + 1) (k : ℝ) n q =
      ((n : ℝ) - (k : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) * ((q : ℝ) - 1) *
          kravchukPoly m (k : ℝ) n q -
        (k : ℝ) * kravchukPoly m ((k - 1 : ℕ) : ℝ) n q by
    field_simp [hm1_ne]
    linarith
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  rw [kravchukPoly_def, Finset.mul_sum]
  have hsplit : ∀ j ∈ Finset.range (m + 2),
      ((m + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (m + 1 - j) *
        Ring.choose (k : ℝ) j * Ring.choose ((n : ℝ) - (k : ℝ)) (m + 1 - j)) =
      (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (m + 1 - j) * Ring.choose (k : ℝ) j *
          (((m + 1 - j : ℕ) : ℝ) * Ring.choose ((n : ℝ) - (k : ℝ)) (m + 1 - j)) +
        (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (m + 1 - j) *
          ((j : ℝ) * Ring.choose (k : ℝ) j) * Ring.choose ((n : ℝ) - (k : ℝ)) (m + 1 - j) := by
    intro j hj
    have hle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : ((m + 1 - j : ℕ) : ℝ) + (j : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hle
    rw [← hcast]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hfirst : (∑ j ∈ Finset.range (m + 2),
      (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (m + 1 - j) * Ring.choose (k : ℝ) j *
        (((m + 1 - j : ℕ) : ℝ) * Ring.choose ((n : ℝ) - (k : ℝ)) (m + 1 - j))) =
      ((n : ℝ) - (k : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) * ((q : ℝ) - 1) * kravchukPoly m (k : ℝ) n q +
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (m + 1 - j) * ((j : ℝ) * Ring.choose (k : ℝ) j) *
            Ring.choose ((n : ℝ) - (k : ℝ)) (m - j) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]
    have hterm1 : ∀ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (m + 1 - j) * Ring.choose (k : ℝ) j *
          (((m + 1 - j : ℕ) : ℝ) * Ring.choose ((n : ℝ) - (k : ℝ)) (m + 1 - j)) =
        ((n : ℝ) - (k : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) * ((q : ℝ) - 1) *
            ((-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (m - j) * Ring.choose (k : ℝ) j *
              Ring.choose ((n : ℝ) - (k : ℝ)) (m - j)) +
          (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (m + 1 - j) * ((j : ℝ) * Ring.choose (k : ℝ) j) *
            Ring.choose ((n : ℝ) - (k : ℝ)) (m - j) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [hsub, ring_choose_mul_succ ((n : ℝ) - (k : ℝ)) (m - j), pow_succ]
      have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hjm
      rw [hmj]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm1, Finset.sum_add_distrib, ← Finset.mul_sum, ← kravchukPoly_def]
  have hsecond : (∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (m + 1 - j) * ((j : ℝ) * Ring.choose (k : ℝ) j) *
        Ring.choose ((n : ℝ) - (k : ℝ)) (m - j)) +
      (∑ j ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (m + 1 - j) *
          ((j : ℝ) * Ring.choose (k : ℝ) j) * Ring.choose ((n : ℝ) - (k : ℝ)) (m + 1 - j)) =
      -(k : ℝ) * kravchukPoly m ((k - 1 : ℕ) : ℝ) n q := by
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ' _ (m + 1)]
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]
    have hs1 : (∑ l ∈ Finset.range m,
        (-1 : ℝ) ^ (l + 1) * ((q : ℝ) - 1) ^ (m + 1 - (l + 1)) *
          (((l + 1 : ℕ) : ℝ) * Ring.choose (k : ℝ) (l + 1)) *
          Ring.choose ((n : ℝ) - (k : ℝ)) (m - (l + 1))) =
        -(k : ℝ) * ∑ l ∈ Finset.range m,
          (-1 : ℝ) ^ l * ((q : ℝ) - 1) ^ (m - l) * Ring.choose ((k : ℝ) - 1) l *
            Ring.choose ((n : ℝ) - (k : ℝ)) (m - 1 - l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ring_choose_succ_abs (k : ℝ) l, Nat.add_sub_add_right,
        show m - (l + 1) = m - 1 - l by omega, pow_succ]
      ring
    have hs2 : (∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (l + 1) * ((q : ℝ) - 1) ^ (m + 1 - (l + 1)) *
          (((l + 1 : ℕ) : ℝ) * Ring.choose (k : ℝ) (l + 1)) *
          Ring.choose ((n : ℝ) - (k : ℝ)) (m + 1 - (l + 1))) =
        -(k : ℝ) * ∑ l ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ l * ((q : ℝ) - 1) ^ (m - l) * Ring.choose ((k : ℝ) - 1) l *
            Ring.choose ((n : ℝ) - (k : ℝ)) (m - l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ring_choose_succ_abs (k : ℝ) l, Nat.add_sub_add_right, pow_succ]
      ring
    rw [hs1, hs2, ← mul_add, Finset.sum_range_succ _ m, ← add_assoc, ← Finset.sum_add_distrib]
    have hpas : (∑ l ∈ Finset.range m,
        ((-1 : ℝ) ^ l * ((q : ℝ) - 1) ^ (m - l) * Ring.choose ((k : ℝ) - 1) l *
            Ring.choose ((n : ℝ) - (k : ℝ)) (m - 1 - l) +
          (-1 : ℝ) ^ l * ((q : ℝ) - 1) ^ (m - l) * Ring.choose ((k : ℝ) - 1) l *
            Ring.choose ((n : ℝ) - (k : ℝ)) (m - l))) +
        (-1 : ℝ) ^ m * ((q : ℝ) - 1) ^ (m - m) * Ring.choose ((k : ℝ) - 1) m *
          Ring.choose ((n : ℝ) - (k : ℝ)) (m - m) =
        kravchukPoly m ((k - 1 : ℕ) : ℝ) n q := by
      rw [kravchukPoly_def, hk_sub,
        show (n : ℝ) - ((k : ℝ) - 1) = ((n : ℝ) - (k : ℝ)) + 1 by ring,
        Finset.sum_range_succ _ m]
      congr 1
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlm : l < m := Finset.mem_range.mp hl
        have hsub_l : m - l = (m - 1 - l) + 1 := by omega
        rw [← mul_add, hsub_l, ← Ring.choose_succ_succ ((n : ℝ) - (k : ℝ)) (m - 1 - l)]
      · simp
    rw [hpas]
  rw [hfirst, add_assoc, hsecond]
  ring

/-! ### 5. Dynamic Programming Algorithm -/

/-- Mutable two-array state `(krav, lam)` of size `n + 1` in Algorithm 3.5. -/
structure HammingDPState (n : ℕ) where
  /-- Current Kravchuk polynomial evaluations `krav[0..n]`. -/
  krav : Fin (n + 1) → ℝ
  /-- Accumulated partial eigenvalue sums `lambda[0..n]`. -/
  lam : Fin (n + 1) → ℝ

/-- Single outer-loop iteration $i \in \{1, \dots, p\}$ of Algorithm 3.5 (`main.tex:505-512`),
performing Step 3(a) in strictly descending order $k = n, n - 1, \dots, 1$ via sequential in-place
updates, Step 3(b) at $k = 0$, and Step 3(c) accumulating `lam[k] ← lam[k] + krav[k]`. -/
noncomputable def hammingDPStep (n q i : ℕ) (st : HammingDPState n) : HammingDPState n :=
  let kravDesc : Fin (n + 1) → ℝ :=
    ((List.range n).reverse.map (· + 1)).foldl
      (fun (arr : Fin (n + 1) → ℝ) (k : ℕ) ↦
        if hk : k ≤ n then
          let idx : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
          let idxPrev : Fin (n + 1) := ⟨k - 1, Nat.lt_succ_of_le ((Nat.sub_le k 1).trans hk)⟩
          Function.update arr idx
            ((((n : ℝ) - (k : ℝ) - (i : ℝ) + 1) * ((q : ℝ) - 1) / (i : ℝ)) * arr idx -
              ((k : ℝ) / (i : ℝ)) * arr idxPrev)
        else arr)
      st.krav
  let kravNext : Fin (n + 1) → ℝ :=
    Function.update kravDesc 0
      ((((n : ℝ) - (i : ℝ) + 1) * ((q : ℝ) - 1) / (i : ℝ)) * kravDesc 0)
  let lamNext : Fin (n + 1) → ℝ := fun k ↦ st.lam k + kravNext k
  ⟨kravNext, lamNext⟩

/-- Execution of Steps 1--3 of Algorithm 3.5 across iterations $i = 1, 2, \dots, p$
(`main.tex:503-512`). -/
noncomputable def hammingDPRun (n q p : ℕ) : HammingDPState n :=
  ((List.range p).map (· + 1)).foldl (fun st i ↦ hammingDPStep n q i st)
    ⟨fun _ ↦ 1, fun _ ↦ 0⟩

/-- **Algorithm 3.5**: Dynamic programming computation of the Hoffman lower
bound for the Hamming graph power $H(n, q)^p$. -/
noncomputable def hammingHoffmanDP (n q p : ℕ) : ℝ :=
  if hn : 1 ≤ n then
    let st := hammingDPRun n q p
    let lamMax := st.lam 0
    let lamMin := (Finset.Icc (1 : ℕ) n).inf' (Finset.nonempty_Icc.mpr hn) fun k ↦
      if hk : k ≤ n then st.lam ⟨k, Nat.lt_succ_of_le hk⟩ else 0
    1 + lamMax / (-lamMin)
  else 1

private lemma foldl_desc_krav {n q i : ℕ} (arr₀ : Fin (n + 1) → ℝ) :
    ∀ (m : ℕ), m ≤ n →
      ∀ j : Fin (n + 1),
        (((List.range m).reverse.map (· + 1)).foldl
          (fun (arr : Fin (n + 1) → ℝ) (k : ℕ) ↦
            if hk : k ≤ n then
              let idx : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
              let idxPrev : Fin (n + 1) := ⟨k - 1, Nat.lt_succ_of_le ((Nat.sub_le k 1).trans hk)⟩
              Function.update arr idx
                ((((n : ℝ) - (k : ℝ) - (i : ℝ) + 1) * ((q : ℝ) - 1) / (i : ℝ)) * arr idx -
                  ((k : ℝ) / (i : ℝ)) * arr idxPrev)
            else arr)
          arr₀) j =
          if 1 ≤ j.val ∧ j.val ≤ m then
            (((n : ℝ) - (j.val : ℝ) - (i : ℝ) + 1) * ((q : ℝ) - 1) / (i : ℝ)) * arr₀ j -
              ((j.val : ℝ) / (i : ℝ)) * arr₀ ⟨j.val - 1, by omega⟩
          else arr₀ j
  | 0, _, j => by
    have hnot : ¬ (1 ≤ j.val ∧ j.val ≤ 0) := by omega
    simp only [List.range_zero, List.reverse_nil, List.map_nil, List.foldl_nil, hnot, ↓reduceIte]
  | m + 1, hm, j => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.foldl_cons]
    have hm1_le : m + 1 ≤ n := hm
    simp only [hm1_le, ↓reduceDIte, Nat.add_sub_cancel]
    let arr1 := Function.update arr₀ ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩
      ((((n : ℝ) - ((m + 1 : ℕ) : ℝ) - (i : ℝ) + 1) * ((q : ℝ) - 1) / (i : ℝ)) *
          arr₀ ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ -
        (((m + 1 : ℕ) : ℝ) / (i : ℝ)) * arr₀ ⟨m, Nat.lt_succ_of_le (by omega)⟩)
    rw [foldl_desc_krav arr1 m (by omega) j]
    by_cases hjm : 1 ≤ j.val ∧ j.val ≤ m
    · have hne1 : j ≠ ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ := fun h ↦ by
        have := congrArg Fin.val h
        dsimp at this
        omega
      have hne2 : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ :=
        fun h ↦ by
          have := congrArg Fin.val h
          dsimp at this
          omega
      have hj_ext : 1 ≤ j.val ∧ j.val ≤ m + 1 := ⟨hjm.1, by omega⟩
      simp [hjm, hj_ext, arr1, Function.update_of_ne hne1, Function.update_of_ne hne2]
    · simp only [hjm, ↓reduceIte]
      by_cases hjeq : j.val = m + 1
      · have hj_fin : j = ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ := Fin.ext hjeq
        subst hj_fin
        simp [arr1]
      · have hj_not : ¬ (1 ≤ j.val ∧ j.val ≤ m + 1) := by omega
        have hne1 : j ≠ ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ := fun h ↦
          hjeq (congrArg Fin.val h)
        simp [hj_not, arr1, Function.update_of_ne hne1]

/-- **Loop Invariant for Algorithm 3.5**: after $p$ iterations, `krav[k]`
equals $\mathcal{K}_p(k; n, q)$ and `lam[k]` equals $\sum_{i=1}^p \mathcal{K}_i(k; n, q)$ for all
`k : Fin (n + 1)`. -/
theorem hammingDPRun_invariant (n q p : ℕ) (k : Fin (n + 1)) :
    (hammingDPRun n q p).krav k = kravchukPoly p (k.val : ℝ) n q ∧
      (hammingDPRun n q p).lam k = ∑ i ∈ Finset.Icc 1 p, kravchukPoly i (k.val : ℝ) n q := by
  induction p generalizing k with
  | zero =>
    simp [hammingDPRun]
  | succ p ih =>
    have hrun : hammingDPRun n q (p + 1) = hammingDPStep n q (p + 1) (hammingDPRun n q p) := by
      simp [hammingDPRun, List.range_succ]
    rw [hrun]
    have hkrav_next : (hammingDPStep n q (p + 1) (hammingDPRun n q p)).krav k =
        kravchukPoly (p + 1) (k.val : ℝ) n q := by
      dsimp only [hammingDPStep]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Function.update_self, Fin.val_zero, Nat.cast_zero]
        have hdesc0 := foldl_desc_krav (i := p + 1) (q := q) (hammingDPRun n q p).krav n le_rfl 0
        simp only [Fin.val_zero, nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte] at hdesc0
        rw [hdesc0]
        have hih0 := (ih 0).1
        simp only [Fin.val_zero, Nat.cast_zero] at hih0
        rw [hih0]
        simpa using (kravchukPoly_recurrence_zero (n := n) (q := q) (p := p + 1) (i := p + 1)
          (Nat.succ_pos p) le_rfl).symm
      · have hk_pos : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hk0)
        rw [Function.update_of_ne hk0]
        have hdesc := foldl_desc_krav (i := p + 1) (q := q) (hammingDPRun n q p).krav n le_rfl k
        have hcond : 1 ≤ k.val ∧ k.val ≤ n := ⟨hk_pos, Nat.lt_succ_iff.mp k.isLt⟩
        rw [hdesc]
        simp only [hcond, and_self, ↓reduceIte]
        rw [(ih k).1, (ih ⟨k.val - 1, by omega⟩).1]
        simpa using (kravchukPoly_recurrence_pos (n := n) (q := q) (p := p + 1) (i := p + 1)
          (Nat.succ_pos p) le_rfl hk_pos).symm
    refine ⟨hkrav_next, ?_⟩
    change (hammingDPRun n q p).lam k + (hammingDPStep n q (p + 1) (hammingDPRun n q p)).krav k = _
    rw [(ih k).2, hkrav_next]
    have hIcc : Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- **Correctness of Algorithm 3.5**: for all `1 ≤ n`, `2 ≤ q`, and
`1 ≤ p ≤ n`, `hammingHoffmanDP n q p` computes the exact Hoffman lower bound of Theorem 3.3. -/
theorem hammingHoffmanDP_eq_closed_form {n q p : ℕ} (hn : 1 ≤ n) :
    hammingHoffmanDP n q p =
      1 + (∑ i ∈ Finset.Icc 1 p, ((q : ℝ) - 1) ^ i * (n.choose i : ℝ)) /
        (-(Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn)
          (fun k ↦ ∑ i ∈ Finset.Icc 1 p, kravchukPoly i (k : ℝ) n q)) := by
  dsimp only [hammingHoffmanDP]
  simp only [hn, ↓reduceDIte]
  have h0 : (hammingDPRun n q p).lam 0 =
      ∑ i ∈ Finset.Icc 1 p, ((q : ℝ) - 1) ^ i * (n.choose i : ℝ) := by
    rw [(hammingDPRun_invariant n q p 0).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa using kravchukPoly_at_zero i n q
  have hmin : ((Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) fun k ↦
      if hk : k ≤ n then (hammingDPRun n q p).lam ⟨k, Nat.lt_succ_of_le hk⟩ else 0) =
      (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn)
        (fun k ↦ ∑ i ∈ Finset.Icc 1 p, kravchukPoly i (k : ℝ) n q) := by
    refine Finset.inf'_congr (Finset.nonempty_Icc.mpr hn) rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    simp only [hkn, ↓reduceDIte]
    exact (hammingDPRun_invariant n q p ⟨k, Nat.lt_succ_of_le hkn⟩).2
  rw [h0, hmin]

/-- **Chromatic Soundness of Algorithm 3.5**: for all `1 ≤ n`, `2 ≤ q`, and
`1 ≤ p ≤ n`, `hammingHoffmanDP n q p` bounds $\chi(H(n, q)^p)$ from below. -/
theorem hammingHoffmanDP_le_chromaticNumber {n q p : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) (hp1 : 1 ≤ p)
    (hp_le : p ≤ n) :
    hammingHoffmanDP n q p ≤ (((hammingGraphH n q).graphPower p).chromaticNumber.toNat : ℝ) := by
  rw [hammingHoffmanDP_eq_closed_form hn]
  exact hamming_power_hoffman_bound hn hq hp1 hp_le

/-- Exact number of constant-time array updates performed in Step 3 of Algorithm 3.5 across all $p$
iterations (`main.tex:228, 524`): $n$ updates in Step 3(a), $1$ update in Step 3(b), and $n + 1$
updates in Step 3(c) per iteration. -/
def hammingDPStepUpdates (n p : ℕ) : ℕ :=
  ((List.range p).map fun _ ↦ ((List.range n).length + 1 + (n + 1))).sum

/-- Total allocated array cells across `krav` and `lambda` in Algorithm 3.5 (`main.tex:524`). -/
def hammingDPSpaceCells (n : ℕ) : ℕ :=
  2 * (n + 1)

/-- Step 3 of Algorithm 3.5 performs $p(2n + 2) = O(np)$ constant-time array updates, independent
of $q$, using $2(n + 1) = O(n)$ array entries (`\label{algo:3.5}`, `main.tex:524-527`). -/
theorem hammingDPStepUpdates_eq (n p : ℕ) :
    hammingDPStepUpdates n p = p * (2 * n + 2) ∧ hammingDPSpaceCells n ≤ 4 * n + 2 := by
  refine ⟨?_, by dsimp [hammingDPSpaceCells]; omega⟩
  simp only [hammingDPStepUpdates, List.length_range, List.map_const', List.sum_replicate,
    smul_eq_mul]
  ring

/-- Concrete complexity example from Section 1 (`main.tex:228`): for $(n, q, p) = (10, 3, 5)$,
Step 3 of Algorithm 3.5 performs `110` array updates (versus $q^n = 59,049$ vertices). -/
theorem hammingDPStepUpdates_ten_three_five :
    hammingDPStepUpdates 10 5 = 110 ∧ (3 : ℕ) ^ 10 = 59049 := by
  rw [(hammingDPStepUpdates_eq 10 5).1]
  norm_num

end Papers.arxiv_2601_01962

end
