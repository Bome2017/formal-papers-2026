module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "On a function
   related to the Chermak-Delgado measure of a finite group", arXiv:2607.19588,
   https://arxiv.org/abs/2607.19588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19588.Defs
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Realization of $1 / d$ and Non-Realizability of Squarefree Values

Formalizes the finite $p$-groups $G_p^n$ (`RealizationGroup p n`), multiplicativity of the
Chermak–Delgado ratio $f$ over arbitrary finite products, and Theorem 1.2 of Marius Tărnăuceanu,
*On a function related to the Chermak-Delgado measure of a finite group* (`arXiv:2607.19588`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_19588.RealizationGroup`: the finite $p$-group $G_p^n$ of order
  $p^{n + n(n-1)/2}$ with $m(G_p^n) = p^{n^2}$ and $f(G_p^n) = 1 / p^n$ for prime $p$ and
  $n \ge 2$.
- `Papers.arxiv_2607_19588.chermakDelgadoRatio_pi`: multiplicativity of $f$ on arbitrary
  finite direct products.
- `Papers.arxiv_2607_19588.exists_chermakDelgadoRatio_eq_inv_of_two_le_factorization`:
  Theorem 1.2 (1), realizing $f(G) = 1 / d$ whenever $d = 1$ or every prime factor of $d$ has
  multiplicity at least $2$.
- `Papers.arxiv_2607_19588.chermakDelgadoRatio_ne_inv_of_squarefree`,
  `Papers.arxiv_2607_19588.not_exists_chermakDelgadoRatio_eq_inv_of_squarefree`:
  Theorem 1.2 (2), showing no finite group satisfies $f(G) = 1 / d$ when $d > 1$ is squarefree.
- `Papers.arxiv_2607_19588.theorem_1_2`: bundled statement of Theorem 1.2.

## Source correspondence

- Section 1, Theorem 1.2 (`paper.tex:100-106`) and Section 2, Proof of Theorem 1.2
  (`paper.tex:177-194`).

## Formalization Notes

None (the internal self-reference to "item 3 of Theorem 1.2" at `paper.tex:190` refers to
item 3 of Theorem 1.1).
-/

public section

namespace Papers.arxiv_2607_19588

/-- The finite $p$-group $G_p^n$ (`paper.tex:179-188`), modeled by pairs $(v, w)$ with
$v \in (\mathbb{Z}/p\mathbb{Z})^n$ and $w \in (\mathbb{Z}/p\mathbb{Z})^{\binom{n}{2}}$ where
$(v_1, w_1)(v_2, w_2) = (v_1 + v_2, (w_{1,ij} + w_{2,ij} + v_{1,i} v_{2,j})_{i<j})$. -/
@[ext]
structure RealizationGroup (p n : ℕ) where
  /-- The abelianization vector $(v_1, \dots, v_n) \in (\mathbb{Z}/p\mathbb{Z})^n$. -/
  vec : Fin n → ZMod p
  /-- The central commutator coordinates indexed by ordered pairs $i < j$. -/
  alt : { q : Fin n × Fin n // q.1 < q.2 } → ZMod p

namespace RealizationGroup

open scoped commutatorElement

instance instMul (p n : ℕ) : Mul (RealizationGroup p n) where
  mul a b := ⟨a.vec + b.vec, fun q ↦ a.alt q + b.alt q + a.vec q.1.1 * b.vec q.1.2⟩

instance instOne (p n : ℕ) : One (RealizationGroup p n) where
  one := ⟨0, 0⟩

instance instInv (p n : ℕ) : Inv (RealizationGroup p n) where
  inv a := ⟨-a.vec, fun q ↦ -a.alt q + a.vec q.1.1 * a.vec q.1.2⟩

/-- The `vec` coordinate of a product in `RealizationGroup p n`. -/
@[simp]
theorem mul_vec {p n : ℕ} (a b : RealizationGroup p n) : (a * b).vec = a.vec + b.vec := rfl

/-- The `alt` coordinate of a product in `RealizationGroup p n`. -/
@[simp]
theorem mul_alt {p n : ℕ} (a b : RealizationGroup p n) (q : { q : Fin n × Fin n // q.1 < q.2 }) :
    (a * b).alt q = a.alt q + b.alt q + a.vec q.1.1 * b.vec q.1.2 := rfl

/-- The `vec` coordinate of `1` in `RealizationGroup p n`. -/
@[simp]
theorem one_vec {p n : ℕ} : (1 : RealizationGroup p n).vec = 0 := rfl

/-- The `alt` coordinate of `1` in `RealizationGroup p n`. -/
@[simp]
theorem one_alt {p n : ℕ} : (1 : RealizationGroup p n).alt = 0 := rfl

/-- The `vec` coordinate of an inverse in `RealizationGroup p n`. -/
@[simp]
theorem inv_vec {p n : ℕ} (a : RealizationGroup p n) : a⁻¹.vec = -a.vec := rfl

/-- The `alt` coordinate of an inverse in `RealizationGroup p n`. -/
@[simp]
theorem inv_alt {p n : ℕ} (a : RealizationGroup p n) (q : { q : Fin n × Fin n // q.1 < q.2 }) :
    a⁻¹.alt q = -a.alt q + a.vec q.1.1 * a.vec q.1.2 := rfl

instance instGroup (p n : ℕ) : Group (RealizationGroup p n) where
  mul_assoc a b c := by
    ext q
    · simp [add_assoc]
    · simp only [mul_alt, mul_vec, Pi.add_apply]; ring
  one_mul a := by ext q <;> simp
  mul_one a := by ext q <;> simp
  inv_mul_cancel a := by
    ext q
    · simp
    · simp only [mul_alt, inv_alt, inv_vec, Pi.neg_apply, one_alt, Pi.zero_apply]; ring

/-- The `vec` coordinate of a natural power in `RealizationGroup p n`. -/
@[simp]
theorem pow_vec {p n : ℕ} (a : RealizationGroup p n) (k : ℕ) :
    (a ^ k).vec = k • a.vec := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_vec, ih, succ_nsmul]

private def toEquiv (p n : ℕ) :
    RealizationGroup p n ≃ (Fin n → ZMod p) × ({ q : Fin n × Fin n // q.1 < q.2 } → ZMod p) where
  toFun a := (a.vec, a.alt)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (p n : ℕ) [NeZero p] : Fintype (RealizationGroup p n) :=
  Fintype.ofEquiv _ ⟨fun x ↦ ⟨x.1, x.2⟩, fun a ↦ (a.vec, a.alt), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The generator $x_k$ of `RealizationGroup p n`. -/
@[expose]
def genVec (p n : ℕ) (k : Fin n) : RealizationGroup p n := ⟨Pi.single k 1, 0⟩

/-- Definitional expansion of `genVec`. -/
theorem genVec_def (p n : ℕ) (k : Fin n) : genVec p n k = ⟨Pi.single k 1, 0⟩ := rfl

/-- The `vec` coordinate of `genVec p n k`. -/
@[simp]
theorem genVec_vec (p n : ℕ) (k : Fin n) : (genVec p n k).vec = Pi.single k 1 := rfl

/-- The `alt` coordinate of `genVec p n k`. -/
@[simp]
theorem genVec_alt (p n : ℕ) (k : Fin n) : (genVec p n k).alt = 0 := rfl

/-- The central commutator generator $x_{i,j}$ ($i < j$) of `RealizationGroup p n`. -/
@[expose]
def genAlt {p n : ℕ} {i j : Fin n} (hij : i < j) : RealizationGroup p n :=
  ⟨0, Pi.single ⟨(i, j), hij⟩ 1⟩

/-- Definitional expansion of `genAlt`. -/
theorem genAlt_def {p n : ℕ} {i j : Fin n} (hij : i < j) :
    (genAlt (p := p) hij) = ⟨0, Pi.single ⟨(i, j), hij⟩ 1⟩ := rfl

/-- The `vec` coordinate of `genAlt hij`. -/
@[simp]
theorem genAlt_vec {p n : ℕ} {i j : Fin n} (hij : i < j) :
    (genAlt (p := p) hij).vec = 0 := rfl

/-- The `alt` coordinate of `genAlt hij`. -/
@[simp]
theorem genAlt_alt {p n : ℕ} {i j : Fin n} (hij : i < j) :
    (genAlt (p := p) hij).alt = Pi.single ⟨(i, j), hij⟩ 1 := rfl

private def eVec (p n : ℕ) (k : Fin n) :
    Multiplicative (ZMod p) →* RealizationGroup p n where
  toFun x := ⟨Pi.single k (Multiplicative.toAdd x), 0⟩
  map_one' := by ext q <;> simp
  map_mul' x y := by
    ext q
    · simp [Pi.single_add]
    · simp only [mul_alt, Pi.zero_apply, zero_add]
      by_cases hi : q.1.1 = k
      · subst hi; simp [Pi.single_eq_of_ne q.2.ne.symm]
      · simp [Pi.single_eq_of_ne hi]

private def eAlt {p n : ℕ} (q : { q : Fin n × Fin n // q.1 < q.2 }) :
    Multiplicative (ZMod p) →* RealizationGroup p n where
  toFun x := ⟨0, Pi.single q (Multiplicative.toAdd x)⟩
  map_one' := by ext r <;> simp
  map_mul' x y := by ext r <;> simp [Pi.single_add]

private lemma eVec_apply (p n : ℕ) (k : Fin n) (x : Multiplicative (ZMod p)) :
    eVec p n k x = ⟨Pi.single k (Multiplicative.toAdd x), 0⟩ := rfl

private lemma eAlt_apply {p n : ℕ} (q : { q : Fin n × Fin n // q.1 < q.2 })
    (x : Multiplicative (ZMod p)) :
    eAlt q x = ⟨0, Pi.single q (Multiplicative.toAdd x)⟩ := rfl

/-- Every generator $x_k$ satisfies $x_k^p = 1$. -/
theorem genVec_pow_eq_one (p n : ℕ) (k : Fin n) : genVec p n k ^ p = 1 := by
  have h0 : genVec p n k = eVec p n k (Multiplicative.ofAdd 1) := by
    ext q <;> simp [eVec_apply]
  rw [h0, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero,
    map_one]

/-- Every generator $x_{i,j}$ satisfies $x_{i,j}^p = 1$. -/
theorem genAlt_pow_eq_one (p : ℕ) {n : ℕ} {i j : Fin n} (hij : i < j) :
    (genAlt (p := p) hij) ^ p = 1 := by
  have h0 : (genAlt (p := p) hij) = eAlt ⟨(i, j), hij⟩ (Multiplicative.ofAdd 1) := by
    ext r <;> simp [eAlt_apply]
  rw [h0, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero,
    map_one]

/-- Explicit formula for the commutator `⁅a, b⁆` in `RealizationGroup p n`. -/
theorem commutatorElement_eq {p n : ℕ} (a b : RealizationGroup p n) :
    ⁅a, b⁆ = ⟨0, fun q ↦ a.vec q.1.1 * b.vec q.1.2 - b.vec q.1.1 * a.vec q.1.2⟩ := by
  rw [commutatorElement_def]
  ext q
  · simp
  · simp only [mul_alt, mul_vec, inv_alt, inv_vec, Pi.add_apply, Pi.neg_apply]; ring

/-- The commutator `[x_i, x_j]` equals `x_{i,j}` whenever `i < j`. -/
theorem commutatorElement_genVec (p : ℕ) {n : ℕ} {i j : Fin n} (hij : i < j) :
    ⁅genVec p n i, genVec p n j⁆ = genAlt hij := by
  rw [commutatorElement_eq]
  ext q
  · simp
  · simp only [genVec_vec, genAlt_alt]
    have hzero : (Pi.single j (1 : ZMod p) : Fin n → ZMod p) q.1.1 *
        (Pi.single i (1 : ZMod p) : Fin n → ZMod p) q.1.2 = 0 := by
      by_cases hji : q.1.1 = j
      · have hne : q.1.2 ≠ i := fun hqi ↦ hij.asymm (hji ▸ hqi ▸ q.2)
        simp [Pi.single_eq_of_ne hne]
      · simp [Pi.single_eq_of_ne hji]
    rw [hzero, sub_zero]
    by_cases h1 : q.1.1 = i
    · by_cases h2 : q.1.2 = j
      · obtain rfl : q = ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext h1 h2)
        simp
      · have hq : q ≠ ⟨(i, j), hij⟩ := fun h ↦ h2 (congrArg (fun r ↦ r.1.2) h)
        simp [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne hq]
    · have hq : q ≠ ⟨(i, j), hij⟩ := fun h ↦ h1 (congrArg (fun r ↦ r.1.1) h)
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne hq]

private lemma mem_center_of_vec_eq_zero {p n : ℕ} {a : RealizationGroup p n} (ha : a.vec = 0) :
    a ∈ Subgroup.center (RealizationGroup p n) := by
  rw [Subgroup.mem_center_iff]
  intro b
  ext q <;> simp [ha, add_comm]

/-- Every generator $x_{i,j}$ belongs to the center of `RealizationGroup p n`. -/
theorem genAlt_mem_center {p n : ℕ} {i j : Fin n} (hij : i < j) :
    (genAlt (p := p) hij) ∈ Subgroup.center (RealizationGroup p n) :=
  mem_center_of_vec_eq_zero rfl

private lemma alt_mem_of_genAlt_mem {p n : ℕ} (H : Subgroup (RealizationGroup p n))
    (hgen : ∀ q : { q : Fin n × Fin n // q.1 < q.2 }, (genAlt (p := p) q.2) ∈ H)
    (w : { q : Fin n × Fin n // q.1 < q.2 } → ZMod p) :
    (⟨0, w⟩ : RealizationGroup p n) ∈ H := by
  have hS : ∀ S : Finset { q : Fin n × Fin n // q.1 < q.2 },
      ∀ u : { q : Fin n × Fin n // q.1 < q.2 } → ZMod p,
        (∀ q ∉ S, u q = 0) → (⟨0, u⟩ : RealizationGroup p n) ∈ H := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u hu
      have hu0 : u = 0 := funext fun q ↦ hu q (Finset.notMem_empty q)
      rw [hu0]
      exact H.one_mem
    | @insert q S _ ih =>
      intro u hu
      let u' := Function.update u q 0
      have hu' : ∀ r ∉ S, u' r = 0 := fun r hr ↦ by
        by_cases hrq : r = q
        · subst hrq; simp [u']
        · simp [u', hrq, hu r (by simp [Finset.mem_insert, hrq, hr])]
      have hzpow : eAlt q (Multiplicative.ofAdd (u q)) ∈ H := by
        have hz : Multiplicative.ofAdd (u q) =
            (Multiplicative.ofAdd (1 : ZMod p)) ^ (ZMod.cast (u q) : ℤ) := by
          rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, ZMod.intCast_zmod_cast]
        have h1 : eAlt q (Multiplicative.ofAdd (1 : ZMod p)) = genAlt q.2 := by
          ext r <;> simp [eAlt_apply]
        rw [hz, map_zpow, h1]
        exact Subgroup.zpow_mem H (hgen q) _
      have hmul : (⟨0, u'⟩ : RealizationGroup p n) * eAlt q (Multiplicative.ofAdd (u q)) =
          ⟨0, u⟩ := by
        ext r
        · simp [eAlt_apply]
        · simp only [mul_alt, Pi.zero_apply, mul_zero, add_zero, eAlt_apply, toAdd_ofAdd, u']
          by_cases hrq : r = q
          · subst hrq; simp
          · simp [Pi.single_eq_of_ne hrq, Function.update_of_ne hrq]
      rw [← hmul]
      exact H.mul_mem (ih u' hu') hzpow
  exact hS Finset.univ w fun q hq ↦ absurd (Finset.mem_univ q) hq

private lemma exists_vec_eq_of_genVec_mem {p n : ℕ} (H : Subgroup (RealizationGroup p n))
    (hgen : ∀ k : Fin n, genVec p n k ∈ H) (v : Fin n → ZMod p) :
    ∃ g ∈ H, g.vec = v := by
  have hT : ∀ T : Finset (Fin n), ∀ u : Fin n → ZMod p,
      (∀ i ∉ T, u i = 0) → ∃ g ∈ H, g.vec = u := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro u hu
      exact ⟨1, H.one_mem, (funext fun i ↦ hu i (Finset.notMem_empty i)).symm⟩
    | @insert k T _ ih =>
      intro u hu
      let u' := Function.update u k 0
      have hu' : ∀ i ∉ T, u' i = 0 := fun i hi ↦ by
        by_cases hik : i = k
        · subst hik; simp [u']
        · simp [u', hik, hu i (by simp [Finset.mem_insert, hik, hi])]
      obtain ⟨g', hg'H, hg'vec⟩ := ih u' hu'
      have hzpow : eVec p n k (Multiplicative.ofAdd (u k)) ∈ H := by
        have hz : Multiplicative.ofAdd (u k) =
            (Multiplicative.ofAdd (1 : ZMod p)) ^ (ZMod.cast (u k) : ℤ) := by
          rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, ZMod.intCast_zmod_cast]
        have h1 : eVec p n k (Multiplicative.ofAdd (1 : ZMod p)) = genVec p n k := by
          ext r <;> simp [eVec_apply]
        rw [hz, map_zpow, h1]
        exact Subgroup.zpow_mem H (hgen k) _
      refine ⟨g' * eVec p n k (Multiplicative.ofAdd (u k)), H.mul_mem hg'H hzpow, ?_⟩
      ext i
      simp only [mul_vec, Pi.add_apply, hg'vec, eVec_apply, toAdd_ofAdd, u']
      by_cases hik : i = k
      · subst hik; simp
      · simp [Pi.single_eq_of_ne hik, Function.update_of_ne hik]
  exact hT Finset.univ v fun i hi ↦ absurd (Finset.mem_univ i) hi

private lemma closure_genVec_eq_top (p n : ℕ) :
    Subgroup.closure (Set.range (genVec p n)) = ⊤ := by
  have hgenVec : ∀ k : Fin n, genVec p n k ∈ Subgroup.closure (Set.range (genVec p n)) :=
    fun k ↦ Subgroup.subset_closure ⟨k, rfl⟩
  have hgenAlt : ∀ q : { q : Fin n × Fin n // q.1 < q.2 },
      (genAlt (p := p) q.2) ∈ Subgroup.closure (Set.range (genVec p n)) := fun q ↦ by
    rw [← commutatorElement_genVec p q.2, commutatorElement_def]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (hgenVec q.1.1) (hgenVec q.1.2)) (Subgroup.inv_mem _ (hgenVec q.1.1)))
      (Subgroup.inv_mem _ (hgenVec q.1.2))
  rw [eq_top_iff]
  intro a _
  obtain ⟨g, hgH, hgvec⟩ := exists_vec_eq_of_genVec_mem _ hgenVec a.vec
  have hdiff_vec : (g⁻¹ * a).vec = 0 := by simp [hgvec]
  have hdiff_eq : g⁻¹ * a = ⟨0, (g⁻¹ * a).alt⟩ := by ext q <;> simp [hdiff_vec]
  have hdiff_mem : g⁻¹ * a ∈ Subgroup.closure (Set.range (genVec p n)) := by
    rw [hdiff_eq]
    exact alt_mem_of_genAlt_mem _ hgenAlt _
  rw [← mul_inv_cancel_left g a]
  exact Subgroup.mul_mem _ hgH hdiff_mem

/-- The generators $x_k$ and $x_{i,j}$ ($i < j$) generate `RealizationGroup p n`. -/
theorem closure_gens_eq_top (p n : ℕ) :
    Subgroup.closure (Set.range (genVec p n) ∪
      Set.range (fun q : { q : Fin n × Fin n // q.1 < q.2 } ↦
        (genAlt (p := p) q.2))) = ⊤ :=
  eq_top_iff.mpr (closure_genVec_eq_top p n ▸ Subgroup.closure_mono Set.subset_union_left)

private lemma fintype_card_lt_pairs (n : ℕ) :
    Fintype.card { q : Fin n × Fin n // q.1 < q.2 } = n * (n - 1) / 2 := by
  let A : Finset (Fin n × Fin n) := Finset.univ.filter (fun q ↦ q.1 < q.2)
  let B : Finset (Fin n × Fin n) := Finset.univ.filter (fun q ↦ q.2 < q.1)
  let D : Finset (Fin n × Fin n) := Finset.univ.filter (fun q ↦ q.1 = q.2)
  have hB_eq : B = A.map ⟨Prod.swap, Prod.swap_injective⟩ := by
    ext ⟨i, j⟩
    simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun h ↦ ⟨(j, i), h, rfl⟩,
      fun ⟨⟨a, b⟩, hab, heq⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact hab⟩
  have hD_eq : D = Finset.univ.map
      ⟨fun i : Fin n ↦ (i, i), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by
    ext ⟨i, j⟩
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h ↦ h ▸ ⟨i, rfl⟩,
      fun ⟨a, ha⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp ha; rfl⟩
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun q hA hB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB; exact hA.asymm hB
  have hAD : Disjoint A D := Finset.disjoint_left.mpr fun q hA hD ↦ by
    simp only [A, D, Finset.mem_filter, Finset.mem_univ, true_and] at hA hD; exact hA.ne hD
  have hBD : Disjoint B D := Finset.disjoint_left.mpr fun q hB hD ↦ by
    simp only [B, D, Finset.mem_filter, Finset.mem_univ, true_and] at hB hD; exact hB.ne' hD
  have hunion : A ∪ B ∪ D = Finset.univ := by
    ext q
    simp only [Finset.mem_union, A, B, D, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hsum : A.card + B.card + D.card = (Finset.univ : Finset (Fin n × Fin n)).card := by
    rw [← Finset.card_union_of_disjoint hAB,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩), hunion]
  rw [hB_eq, Finset.card_map, hD_eq, Finset.card_map, Finset.card_fin,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
  have hA_card : A.card = n * (n - 1) / 2 := by
    rcases n with _ | m
    · simp at hsum; simp [hsum]
    · have h2 : 2 * A.card = (m + 1) * m := by
        have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
        omega
      rw [Nat.add_one_sub_one, ← h2]
      exact (Nat.mul_div_cancel_left A.card (by omega)).symm
  rw [Fintype.card_subtype]
  exact hA_card

/-- The order of $G_p^n$ is $p^{n + n(n-1)/2}$. -/
theorem natCard_eq (p n : ℕ) [NeZero p] :
    Nat.card (RealizationGroup p n) = p ^ (n + n * (n - 1) / 2) := by
  rw [Nat.card_congr (toEquiv p n), Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_eq_fintype_card (α := ZMod p), ZMod.card p,
    Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
    Nat.card_eq_fintype_card (α := { q : Fin n × Fin n // q.1 < q.2 }),
    fintype_card_lt_pairs n, ← pow_add]

/-- `RealizationGroup p n` is a finite $p$-group for any `[NeZero p]`. -/
theorem isPGroup (p n : ℕ) [NeZero p] : IsPGroup p (RealizationGroup p n) :=
  IsPGroup.of_card (natCard_eq p n)

/-- For $n \ge 2$, an element of `RealizationGroup p n` lies in the center if and only if its
`vec` component is zero. -/
theorem mem_center_iff {p n : ℕ} (hn : 2 ≤ n) (a : RealizationGroup p n) :
    a ∈ Subgroup.center (RealizationGroup p n) ↔ a.vec = 0 := by
  refine ⟨fun ha ↦ ?_, mem_center_of_vec_eq_zero⟩
  ext i
  rw [Pi.zero_apply]
  rw [Subgroup.mem_center_iff] at ha
  by_cases hi0 : i.val = 0
  · let j : Fin n := ⟨1, by omega⟩
    have hij : i < j := by simp [Fin.lt_def, hi0, j]
    have hcomm :=
      congrArg (fun g : RealizationGroup p n ↦ g.alt ⟨(i, j), hij⟩) (ha (genVec p n j))
    simp only [mul_alt, genVec_alt, Pi.zero_apply, genVec_vec, Pi.single_eq_same,
      Pi.single_eq_of_ne hij.ne, add_zero, zero_add] at hcomm
    simpa using hcomm.symm
  · let j : Fin n := ⟨0, by omega⟩
    have hji : j < i := by simp [Fin.lt_def, j]; omega
    have hcomm :=
      congrArg (fun g : RealizationGroup p n ↦ g.alt ⟨(j, i), hji⟩) (ha (genVec p n j))
    simp only [mul_alt, genVec_alt, Pi.zero_apply, genVec_vec, Pi.single_eq_same,
      Pi.single_eq_of_ne hji.ne', add_zero, zero_add] at hcomm
    simpa using hcomm

/-- For $n \ge 2$ and `[NeZero p]`, the center of `RealizationGroup p n` has order
$p^{n(n-1)/2}$. -/
theorem natCard_center (p n : ℕ) [NeZero p] (hn : 2 ≤ n) :
    Nat.card (Subgroup.center (RealizationGroup p n)) = p ^ (n * (n - 1) / 2) := by
  let e : Subgroup.center (RealizationGroup p n) ≃
      ({ q : Fin n × Fin n // q.1 < q.2 } → ZMod p) :=
    { toFun := fun a ↦ a.1.alt
      invFun := fun w ↦ ⟨⟨0, w⟩, (mem_center_iff hn _).mpr rfl⟩
      left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (by
        ext q
        · exact (congrFun ((mem_center_iff hn a).mp ha) q).symm
        · rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod p), ZMod.card p,
    Nat.card_eq_fintype_card (α := { q : Fin n × Fin n // q.1 < q.2 }), fintype_card_lt_pairs n]

private lemma commute_iff {p n : ℕ} (a b : RealizationGroup p n) :
    Commute a b ↔ ∀ i j : Fin n, a.vec i * b.vec j = b.vec i * a.vec j := by
  rw [commute_iff_eq]
  refine ⟨fun h i j ↦ ?_, fun h ↦ by
    ext q
    · simp [add_comm]
    · simp [mul_alt, h q.1.1 q.1.2, add_comm]⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have heq := congrArg (fun g : RealizationGroup p n ↦ g.alt ⟨(i, j), hij⟩) h
    simp only [mul_alt] at heq
    simpa [add_comm, add_left_comm, add_assoc] using heq
  · exact mul_comm _ _
  · have heq := congrArg (fun g : RealizationGroup p n ↦ g.alt ⟨(j, i), hji⟩) h
    simp only [mul_alt] at heq
    have h1 : a.vec j * b.vec i = b.vec j * a.vec i := by
      simpa [add_comm, add_left_comm, add_assoc] using heq
    simpa [mul_comm] using h1.symm

private def vecProj (p n : ℕ) :
    RealizationGroup p n →* Multiplicative (Fin n → ZMod p) where
  toFun a := Multiplicative.ofAdd a.vec
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma natCard_le_card_map_mul_center {p n : ℕ} [NeZero p] (hn : 2 ≤ n)
    (K : Subgroup (RealizationGroup p n)) :
    Nat.card K ≤ Nat.card ↥(K.map (vecProj p n)) *
      Nat.card (Subgroup.center (RealizationGroup p n)) := by
  let φ : K →* Multiplicative (Fin n → ZMod p) := (vecProj p n).comp K.subtype
  have hker : Nat.card φ.ker ≤ Nat.card (Subgroup.center (RealizationGroup p n)) := by
    let f : φ.ker → Subgroup.center (RealizationGroup p n) := fun x ↦
      ⟨x.1.1, (mem_center_iff hn x.1.1).mpr (by
        have hx := x.2
        rw [MonoidHom.mem_ker] at hx
        simpa [φ, vecProj] using hx)⟩
    have hfinj : Function.Injective f := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : Subgroup.center (RealizationGroup p n) →
        RealizationGroup p n) hxy))
    exact Nat.card_le_card_of_injective f hfinj
  have hrange : φ.range = K.map (vecProj p n) := by
    ext x; simp [φ, Subgroup.mem_map, MonoidHom.mem_range]
  have hidx : φ.ker.index = Nat.card ↥(K.map (vecProj p n)) := by
    rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
      hrange]
  have hmul := Subgroup.card_mul_index φ.ker
  rw [hidx] at hmul
  rw [← hmul, mul_comm]
  exact Nat.mul_le_mul_left _ hker

private lemma natCard_map_vecProj_le_prime {p n : ℕ} (hp : p.Prime)
    (K : Subgroup (RealizationGroup p n)) {x : RealizationGroup p n} (hx : x.vec ≠ 0)
    (hcomm : ∀ y ∈ K, Commute x y) :
    Nat.card ↥(K.map (vecProj p n)) ≤ p := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : ∃ i₀ : Fin n, x.vec i₀ ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  let f : ↥(K.map (vecProj p n)) → ZMod p := fun y ↦ (Multiplicative.toAdd y.1) i₀
  have hfinj : Function.Injective f := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hy
    obtain ⟨k₁, hk₁, rfl⟩ := Subgroup.mem_map.mp hy₁
    obtain ⟨k₂, hk₂, rfl⟩ := Subgroup.mem_map.mp hy₂
    have hk_eq : k₁.vec i₀ = k₂.vec i₀ := by simpa [f, vecProj] using hy
    have hc₁ := (commute_iff x k₁).mp (hcomm k₁ hk₁)
    have hc₂ := (commute_iff x k₂).mp (hcomm k₂ hk₂)
    have hvec : k₁.vec = k₂.vec := by
      ext j
      exact mul_left_cancel₀ hi₀ (by rw [hc₁ i₀ j, hc₂ i₀ j, hk_eq])
    apply Subtype.ext
    change vecProj p n k₁ = vecProj p n k₂
    simp [vecProj, hvec]
  calc Nat.card ↥(K.map (vecProj p n)) ≤ Nat.card (ZMod p) :=
        Nat.card_le_card_of_injective f hfinj
    _ = p := by rw [Nat.card_eq_fintype_card, ZMod.card p]

private lemma add_half_mul_pred_add_self (n : ℕ) (hn : 1 ≤ n) :
    n + n * (n - 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
  have h2 : ∃ m, n * (n - 1) = 2 * m := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by rw [← two_mul]; exact mul_assoc 2 k _⟩
    · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_one_sub_one]; ring⟩
  obtain ⟨m, hm⟩ := h2
  have hdiv : n * (n - 1) / 2 = m := by rw [hm, Nat.mul_div_cancel_left _ (by omega)]
  have hmul : n + n * (n - 1) = n ^ 2 := by
    rcases n with _ | r
    · omega
    · simp only [Nat.add_one_sub_one]; ring
  omega

/-- For prime $p$ and $n \ge 2$, the maximum Chermak–Delgado measure of $G_p^n$ is $p^{n^2}$. -/
theorem maxChermakDelgadoMeasure_eq {p n : ℕ} [NeZero p] (hp : p.Prime) (hn : 2 ≤ n) :
    Group.maxChermakDelgadoMeasure (RealizationGroup p n) = p ^ (n ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  let G := RealizationGroup p n
  have hZ : Nat.card (Subgroup.center G) = p ^ (n * (n - 1) / 2) := natCard_center p n hn
  have hG : Nat.card G = p ^ (n + n * (n - 1) / 2) := natCard_eq p n
  have htop_eq : Nat.card G * Nat.card (Subgroup.center G) = p ^ (n ^ 2) := by
    rw [hG, hZ, ← pow_add, add_half_mul_pred_add_self n (by omega)]
  refine le_antisymm ?_ (htop_eq ▸ Group.natCard_mul_center_le_maxChermakDelgadoMeasure G)
  obtain ⟨H, hH⟩ := Group.exists_chermakDelgadoMeasure_eq_max G
  rw [← hH, Subgroup.chermakDelgadoMeasure_def]
  by_cases hH_center : ∀ x ∈ H, x.vec = 0
  · have hH_le := Subgroup.card_le_of_le fun x hx ↦ (mem_center_iff hn x).mpr (hH_center x hx)
    have hC_le : Nat.card ↥(Subgroup.centralizer (H : Set G)) ≤ Nat.card G :=
      Nat.card_le_card_of_injective (Subgroup.centralizer (H : Set G)).subtype
        Subtype.val_injective
    calc Nat.card H * Nat.card ↥(Subgroup.centralizer (H : Set G))
        ≤ Nat.card (Subgroup.center G) * Nat.card G := Nat.mul_le_mul hH_le hC_le
      _ = p ^ (n ^ 2) := by rw [mul_comm, htop_eq]
  · push Not at hH_center
    obtain ⟨x, hxH, hx_ne⟩ := hH_center
    by_cases hcomm_all : ∀ y ∈ H, Commute x y
    · have hH_le : Nat.card H ≤ p * Nat.card (Subgroup.center G) :=
        (natCard_le_card_map_mul_center hn H).trans
          (Nat.mul_le_mul_right _ (natCard_map_vecProj_le_prime hp H hx_ne hcomm_all))
      have hC_comm : ∀ z ∈ Subgroup.centralizer (H : Set G), Commute x z :=
        fun z hz ↦ (commute_iff_eq _ _).mpr (Subgroup.mem_centralizer_iff.mp hz x hxH)
      have hC_le : Nat.card ↥(Subgroup.centralizer (H : Set G)) ≤
          p * Nat.card (Subgroup.center G) :=
        (natCard_le_card_map_mul_center hn _).trans
          (Nat.mul_le_mul_right _ (natCard_map_vecProj_le_prime hp _ hx_ne hC_comm))
      have hexp_le : 2 + 2 * (n * (n - 1) / 2) ≤ n ^ 2 := by
        have hsum := add_half_mul_pred_add_self n (by omega); omega
      calc Nat.card H * Nat.card ↥(Subgroup.centralizer (H : Set G))
          ≤ (p * Nat.card (Subgroup.center G)) * (p * Nat.card (Subgroup.center G)) :=
            Nat.mul_le_mul hH_le hC_le
        _ = p ^ (2 + 2 * (n * (n - 1) / 2)) := by rw [hZ]; ring
        _ ≤ p ^ (n ^ 2) := Nat.pow_le_pow_right hp.pos hexp_le
    · push Not at hcomm_all
      obtain ⟨y, hyH, hxy⟩ := hcomm_all
      have hC_leZ : Subgroup.centralizer (H : Set G) ≤ Subgroup.center G := by
        intro z hz
        rw [mem_center_iff hn z]
        by_contra hz_ne
        have hzk : ∃ k₀ : Fin n, z.vec k₀ ≠ 0 := by
          by_contra hk; push Not at hk; exact hz_ne (funext hk)
        obtain ⟨k₀, hk₀⟩ := hzk
        have hzx := (commute_iff z x).mp
          ((commute_iff_eq _ _).mpr (Subgroup.mem_centralizer_iff.mp hz x hxH).symm)
        have hzy := (commute_iff z y).mp
          ((commute_iff_eq _ _).mpr (Subgroup.mem_centralizer_iff.mp hz y hyH).symm)
        apply hxy
        rw [commute_iff]
        intro i j
        have hmul : (z.vec k₀ * z.vec k₀) * (x.vec i * y.vec j) =
            (z.vec k₀ * z.vec k₀) * (y.vec i * x.vec j) := by
          calc (z.vec k₀ * z.vec k₀) * (x.vec i * y.vec j)
              = (z.vec k₀ * x.vec i) * (z.vec k₀ * y.vec j) := by ring
            _ = (x.vec k₀ * z.vec i) * (y.vec k₀ * z.vec j) := by rw [hzx k₀ i, hzy k₀ j]
            _ = (y.vec k₀ * z.vec i) * (x.vec k₀ * z.vec j) := by ring
            _ = (z.vec k₀ * y.vec i) * (z.vec k₀ * x.vec j) := by rw [← hzy k₀ i, ← hzx k₀ j]
            _ = (z.vec k₀ * z.vec k₀) * (y.vec i * x.vec j) := by ring
        exact mul_left_cancel₀ (mul_ne_zero hk₀ hk₀) hmul
      have hH_le : Nat.card H ≤ Nat.card G :=
        Nat.card_le_card_of_injective H.subtype Subtype.val_injective
      calc Nat.card H * Nat.card ↥(Subgroup.centralizer (H : Set G))
          ≤ Nat.card G * Nat.card (Subgroup.center G) :=
            Nat.mul_le_mul hH_le (Subgroup.card_le_of_le hC_leZ)
        _ = p ^ (n ^ 2) := htop_eq

/-- For prime $p$ and $n \ge 2$, the Chermak–Delgado ratio of $G_p^n$ is $1 / p^n$. -/
theorem chermakDelgadoRatio_eq {p n : ℕ} [NeZero p] (hp : p.Prime) (hn : 2 ≤ n) :
    chermakDelgadoRatio (RealizationGroup p n) = 1 / (p : ℚ) ^ n := by
  rw [chermakDelgadoRatio_def, maxChermakDelgadoMeasure_eq hp hn, natCard_eq p n]
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hexp : 2 * (n + n * (n - 1) / 2) = n ^ 2 + n := by
    have hsum := add_half_mul_pred_add_self n (by omega); omega
  push_cast
  rw [← pow_mul, mul_comm (n + n * (n - 1) / 2) 2, hexp, pow_add]
  field_simp

end RealizationGroup

private def piFinSuccMulEquiv {m : ℕ} (G : Fin (m + 1) → Type*) [∀ i, Group (G i)] :
    (∀ i, G i) ≃* G 0 × ∀ j : Fin m, G j.succ where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  map_mul' _ _ := rfl

private lemma chermakDelgadoRatio_pi_fin :
    ∀ (m : ℕ) (G : Fin m → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)],
      chermakDelgadoRatio (∀ i, G i) = ∏ i, chermakDelgadoRatio (G i)
  | 0, G, _, _ => by
    have : Subsingleton (∀ i : Fin 0, G i) := ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
    have : IsMulCommutative (∀ i : Fin 0, G i) := inferInstance
    rw [(chermakDelgadoRatio_eq_one_iff (∀ i : Fin 0, G i)).mpr this, Fin.prod_univ_zero]
  | m + 1, G, _, _ => by
    rw [chermakDelgadoRatio_congr (piFinSuccMulEquiv G), chermakDelgadoRatio_prod,
      chermakDelgadoRatio_pi_fin m (fun j ↦ G j.succ), Fin.prod_univ_succ]

private def piCongrLeftMulEquiv {ι ι' : Type*} (e : ι ≃ ι') (G : ι → Type*) [∀ i, Group (G i)] :
    (∀ i, G i) ≃* ∀ j, G (e.symm j) :=
  { Equiv.piCongrLeft' G e with map_mul' := fun _ _ ↦ rfl }

/-- Multiplicativity of $f$ over arbitrary finite direct products of finite groups. -/
theorem chermakDelgadoRatio_pi {ι : Type*} [Fintype ι] (G : ι → Type*)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] :
    chermakDelgadoRatio (∀ i, G i) = ∏ i, chermakDelgadoRatio (G i) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [chermakDelgadoRatio_congr (piCongrLeftMulEquiv e G),
    chermakDelgadoRatio_pi_fin (Fintype.card ι) (fun j ↦ G (e.symm j))]
  exact Fintype.prod_equiv e.symm (fun j ↦ chermakDelgadoRatio (G (e.symm j)))
    (fun i ↦ chermakDelgadoRatio (G i)) fun _ ↦ rfl

/-- **Theorem 1.2 (1)** (`paper.tex:103`): if $d = 1$ or every prime $p \mid d$ satisfies
$v_p(d) \ge 2$, then there exists a finite group $G$ with $f(G) = 1 / d$. -/
theorem exists_chermakDelgadoRatio_eq_inv_of_two_le_factorization {d : ℕ} (hd : 0 < d)
    (hexp : d = 1 ∨ ∀ p ∈ d.primeFactors, 2 ≤ d.factorization p) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), chermakDelgadoRatio G = 1 / (d : ℚ) := by
  rcases hexp with rfl | hexp'
  · refine ⟨PUnit, inferInstance, inferInstance, ?_⟩
    rw [(chermakDelgadoRatio_eq_one_iff PUnit).mpr inferInstance]; norm_num
  · let G : d.primeFactors → Type := fun p ↦ RealizationGroup p.1 (d.factorization p.1)
    have hne : ∀ p : d.primeFactors, NeZero p.1 := fun p ↦
      ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    let instGrp : ∀ p : d.primeFactors, Group (G p) := fun _ ↦ inferInstance
    let instFin : ∀ p : d.primeFactors, Finite (G p) := fun p ↦ have := hne p; inferInstance
    refine ⟨∀ p : d.primeFactors, G p, inferInstance, inferInstance, ?_⟩
    rw [chermakDelgadoRatio_pi]
    have hterm : ∀ p : d.primeFactors,
        chermakDelgadoRatio (G p) = 1 / (p.1 : ℚ) ^ (d.factorization p.1) := fun p ↦
      have := hne p
      RealizationGroup.chermakDelgadoRatio_eq (Nat.prime_of_mem_primeFactors p.2) (hexp' p.1 p.2)
    simp_rw [hterm, one_div, Finset.prod_inv_distrib]
    have hprod_nat : (∏ p : d.primeFactors, p.1 ^ d.factorization p.1) = d := by
      rw [Finset.prod_coe_sort d.primeFactors (fun p ↦ p ^ d.factorization p)]
      exact Nat.prod_factorization_pow_eq_self hd.ne'
    have hprod_q : (∏ p : d.primeFactors, (p.1 : ℚ) ^ d.factorization p.1) = (d : ℚ) := by
      exact_mod_cast hprod_nat
    rw [hprod_q]

/-- Squarefree variant of Theorem 1.2 (2): no finite group $G$ satisfies $f(G) = 1 / d$ when
$d > 1$ is squarefree. -/
theorem chermakDelgadoRatio_ne_inv_of_squarefree' {d : ℕ} (hd : 1 < d) (hsq : Squarefree d)
    (G : Type*) [Group G] [Finite G] : chermakDelgadoRatio G ≠ 1 / (d : ℚ) := by
  intro hf
  have hratio : chermakDelgadoRatio G = 1 / (d : ℚ) := hf
  rw [chermakDelgadoRatio_eq_inv_index_min_mul_index_max] at hratio
  set L := Group.chermakDelgadoMin G
  set M := Group.chermakDelgadoMax G
  have hprod_q : (L.index : ℚ) * (M.index : ℚ) = (d : ℚ) := by
    rw [one_div, one_div, inv_inj] at hratio; exact hratio
  have hprod : L.index * M.index = d := by exact_mod_cast hprod_q
  have hsq_dvd : M.index * M.index ∣ d :=
    hprod ▸ Nat.mul_dvd_mul (chermakDelgadoMax_index_dvd_chermakDelgadoMin_index G) dvd_rfl
  have hM_idx : M.index = 1 := Nat.isUnit_iff.mp (hsq M.index hsq_dvd)
  have hM_top : M = ⊤ := Subgroup.index_eq_one.mp hM_idx
  have hL_eq : L = Subgroup.center G := by
    rw [show L = Group.chermakDelgadoMin G from rfl, Group.chermakDelgadoMin_eq_centralizer_max,
      show Group.chermakDelgadoMax G = M from rfl, hM_top, Subgroup.coe_top,
      Subgroup.centralizer_univ]
  have hQ_card : Nat.card (G ⧸ Subgroup.center G) = d := by
    rw [← Subgroup.index_eq_card, ← hL_eq]; rw [hM_idx, mul_one] at hprod; exact hprod
  let Q := G ⧸ Subgroup.center G
  have hZ : IsZGroup Q := IsZGroup.of_squarefree (hQ_card.symm ▸ hsq)
  obtain ⟨N, H, φ, e, hH_cyc, hN_cyc, hcop⟩ := isZGroup_iff_exists_mulEquiv.mp hZ
  let e_prod : N ⋊[φ] H ≃ N × H :=
    ⟨fun x ↦ (x.left, x.right), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hcard_NH : Nat.card N * Nat.card H = d := by
    rw [← hQ_card, Nat.card_congr e.toEquiv, Nat.card_congr e_prod, Nat.card_prod]
  have hN_idx : N.index = Nat.card H :=
    Nat.mul_left_cancel Nat.card_pos (by rw [N.card_mul_index, hQ_card, ← hcard_NH])
  have hH_idx : H.index = Nat.card N :=
    Nat.mul_left_cancel Nat.card_pos
      (by rw [H.card_mul_index, hQ_card, ← hcard_NH, mul_comm (Nat.card N)])
  let π := QuotientGroup.mk' (Subgroup.center G)
  have hN'_comm : IsMulCommutative (N.comap π) := isMulCommutative_comap_of_isCyclic le_rfl N
  have hH'_comm : IsMulCommutative (H.comap π) := isMulCommutative_comap_of_isCyclic le_rfl H
  have h_le_sq : ∀ (K : Subgroup G) [IsMulCommutative K] (k : ℕ),
      K.index = k → 0 < k → d ≤ k * k := fun K _ k hk hk_pos ↦ by
    have hbound := inv_index_sq_le_chermakDelgadoRatio_of_isMulCommutative K
    rw [hk, hf] at hbound
    have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
    have hk_q : (0 : ℚ) < (k : ℚ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hk_pos)
    rw [one_div_le_one_div hk_q hd_pos] at hbound
    exact_mod_cast (by linarith [sq (k : ℚ)] : (d : ℚ) ≤ (k : ℚ) * (k : ℚ))
  have hd_le_H : d ≤ Nat.card H * Nat.card H :=
    h_le_sq (N.comap π) (Nat.card H)
      (by rw [Subgroup.index_comap_of_surjective N (QuotientGroup.mk'_surjective _), hN_idx])
      Nat.card_pos
  have hd_le_N : d ≤ Nat.card N * Nat.card N :=
    h_le_sq (H.comap π) (Nat.card N)
      (by rw [Subgroup.index_comap_of_surjective H (QuotientGroup.mk'_surjective _), hH_idx])
      Nat.card_pos
  have hNH : Nat.card N ≤ Nat.card H :=
    Nat.le_of_mul_le_mul_right (hcard_NH.symm ▸ hd_le_H) Nat.card_pos
  have hHN : Nat.card H ≤ Nat.card N :=
    Nat.le_of_mul_le_mul_left (hcard_NH.symm ▸ hd_le_N) Nat.card_pos
  have heq : Nat.card N = Nat.card H := le_antisymm hNH hHN
  have hH1 : Nat.card H = 1 := by rw [heq, Nat.Coprime, Nat.gcd_self] at hcop; exact hcop
  have hN1 : Nat.card N = 1 := heq.trans hH1
  rw [hN1, hH1, mul_one] at hcard_NH
  omega

/-- **Theorem 1.2 (2)** (`paper.tex:104`): if $d > 1$ is squarefree (every prime factor has
multiplicity $1$), then no finite group $G$ satisfies $f(G) = 1 / d$. -/
theorem chermakDelgadoRatio_ne_inv_of_squarefree {d : ℕ} (hd : 1 < d)
    (hsq : ∀ p ∈ d.primeFactors, d.factorization p = 1) (G : Type*) [Group G] [Finite G] :
    chermakDelgadoRatio G ≠ 1 / (d : ℚ) := by
  have hsq' : Squarefree d := (Nat.squarefree_iff_factorization_le_one (by omega)).mpr fun p ↦ by
    by_cases hp : p ∈ d.primeFactors
    · exact (hsq p hp).le
    · have h0 : d.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
      omega
  exact chermakDelgadoRatio_ne_inv_of_squarefree' hd hsq' G

/-- Existence-negation form of Theorem 1.2 (2) for `Squarefree d`. -/
theorem not_exists_chermakDelgadoRatio_eq_inv_of_squarefree' {d : ℕ} (hd : 1 < d)
    (hsq : Squarefree d) :
    ¬ ∃ (G : Type*) (_ : Group G) (_ : Finite G), chermakDelgadoRatio G = 1 / (d : ℚ) :=
  fun ⟨G, _, _, hG⟩ ↦ chermakDelgadoRatio_ne_inv_of_squarefree' hd hsq G hG

/-- Existence-negation form of Theorem 1.2 (2) (`paper.tex:104`). -/
theorem not_exists_chermakDelgadoRatio_eq_inv_of_squarefree {d : ℕ} (hd : 1 < d)
    (hsq : ∀ p ∈ d.primeFactors, d.factorization p = 1) :
    ¬ ∃ (G : Type*) (_ : Group G) (_ : Finite G), chermakDelgadoRatio G = 1 / (d : ℚ) :=
  fun ⟨G, _, _, hG⟩ ↦ chermakDelgadoRatio_ne_inv_of_squarefree hd hsq G hG

/-- **Theorem 1.2** (`paper.tex:100-106`): for a positive integer $d$, if $d = 1$ or every prime
factor of $d$ appears with exponent at least $2$, then $f(G) = 1 / d$ for some finite group $G$;
if $d > 1$ is squarefree, then $f(G) = 1 / d$ for no finite group $G$. -/
theorem theorem_1_2 {d : ℕ} (hd : 0 < d) :
    ((d = 1 ∨ ∀ p ∈ d.primeFactors, 2 ≤ d.factorization p) →
      ∃ (G : Type) (_ : Group G) (_ : Finite G), chermakDelgadoRatio G = 1 / (d : ℚ)) ∧
    ((1 < d ∧ ∀ p ∈ d.primeFactors, d.factorization p = 1) →
      ¬ ∃ (G : Type*) (_ : Group G) (_ : Finite G), chermakDelgadoRatio G = 1 / (d : ℚ)) :=
  ⟨exists_chermakDelgadoRatio_eq_inv_of_two_le_factorization hd,
    fun ⟨hd1, hsq⟩ ↦ not_exists_chermakDelgadoRatio_eq_inv_of_squarefree hd1 hsq⟩

end Papers.arxiv_2607_19588
