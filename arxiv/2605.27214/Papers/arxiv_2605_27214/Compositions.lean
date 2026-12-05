module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Caballero and Diego Villamizar, "On the cycle structure of the symmetric tensor power
of permutations", arXiv:2605.27214, https://arxiv.org/abs/2605.27214. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.SymmetricPower.Pairing
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Sym.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Data.Sym.Basic

/-!
# Compositions, Multiplicities, Orbits, and Astaiza Order

Combinatorial foundations from Sections 1 and 2 of Sebastian Caballero and Diego Villamizar,
*"On the cycle structure of the symmetric tensor power of permutations"* (`arXiv:2605.27214`):

1. **Multiplicity vectors and weak compositions**: `multiplicityVec`, `piAntidiagEquiv`,
   `monotoneTupleEquiv`, and stars-and-bars counts `card_sym_fin_eq_choose` and
   `card_sym_fin_eq_choose_pred` ($|\mathcal{C}_{n,k}| = \binom{k+n-1}{n-1}$).
2. **Permutation orbits and multinomial cardinality**: `orbitFinset` ($\mathrm{Orb}(\mathbf{i})$),
   permutation invariance, and `card_orbitFinset_eq_multinomial`
   ($|\mathrm{Orb}(\mathbf{i})| = \binom{k}{\mathbf{m}(\mathbf{i})}$).
3. **Astaiza total order on $\mathcal{C}_{n,k}$**: `distinctCount`, `astaizaFinEquiv`, and
   `astaizaFinEquiv_lt_iff` ordering compositions first by number of distinct entries and then
   lexicographically.

## Main declarations

- `Papers.arxiv_2605_27214.multiplicityVec`, `Papers.arxiv_2605_27214.multiplicityVec_def`,
  `Papers.arxiv_2605_27214.multiplicityVec_nil`, `Papers.arxiv_2605_27214.multiplicityVec_ofFn`,
  `Papers.arxiv_2605_27214.multiplicityVec_cons`,
  `Papers.arxiv_2605_27214.multiplicityVec_replicate`,
  `Papers.arxiv_2605_27214.multiplicityVec_append`,
  `Papers.arxiv_2605_27214.multiplicityVec_map_of_injective`,
  `Papers.arxiv_2605_27214.multiplicityVec_map_perm`,
  `Papers.arxiv_2605_27214.multiplicityVec_map_perm_apply`,
  `Papers.arxiv_2605_27214.symMap_replicate`, `Papers.arxiv_2605_27214.symMap_oneEquiv`,
  `Papers.arxiv_2605_27214.ext_multiplicityVec`,
  `Papers.arxiv_2605_27214.multiplicityVec_injective`,
  `Papers.arxiv_2605_27214.sum_multiplicityVec`, `Papers.arxiv_2605_27214.piAntidiagEquiv`,
  `Papers.arxiv_2605_27214.coe_piAntidiagEquiv_apply`,
  `Papers.arxiv_2605_27214.monotoneTupleEquiv`,
  `Papers.arxiv_2605_27214.monotoneTupleEquiv_def`,
  `Papers.arxiv_2605_27214.ofFn_monotoneTupleEquiv`,
  `Papers.arxiv_2605_27214.monotoneTupleEquiv_symm_apply`,
  `Papers.arxiv_2605_27214.monotoneTupleEquiv_ofFn_of_monotone`,
  `Papers.arxiv_2605_27214.card_sym_fin_eq_choose`,
  `Papers.arxiv_2605_27214.card_sym_fin_eq_choose_pred`
- `Papers.arxiv_2605_27214.orbitFinset`, `Papers.arxiv_2605_27214.orbitFinset_def`,
  `Papers.arxiv_2605_27214.mem_orbitFinset`, `Papers.arxiv_2605_27214.orbitFinset_nonempty`,
  `Papers.arxiv_2605_27214.mem_orbitFinset_comp_perm_iff`,
  `Papers.arxiv_2605_27214.image_comp_perm_orbitFinset`,
  `Papers.arxiv_2605_27214.image_perm_comp_orbitFinset`,
  `Papers.arxiv_2605_27214.prod_factorial_multiplicityVec`,
  `Papers.arxiv_2605_27214.multinomial_multiplicityVec_pos`,
  `Papers.arxiv_2605_27214.multinomial_multiplicityVec_mul_prod_factorial`,
  `Papers.arxiv_2605_27214.card_orbitFinset_eq_multinomial`,
  `Papers.arxiv_2605_27214.multinomial_multiplicityVec_map_perm`
- `Papers.arxiv_2605_27214.distinctCount`, `Papers.arxiv_2605_27214.distinctCount_def`,
  `Papers.arxiv_2605_27214.distinctCount_nil`,
  `Papers.arxiv_2605_27214.distinctCount_replicate`,
  `Papers.arxiv_2605_27214.distinctCount_map_perm`,
  `Papers.arxiv_2605_27214.astaizaFinEquiv`, `Papers.arxiv_2605_27214.astaizaFinEquiv_lt_iff`

## Source correspondence

- §1 (`main.tex`, lines 93–96): `multiplicityVec`, `piAntidiagEquiv`, `monotoneTupleEquiv`,
  `card_sym_fin_eq_choose_pred`, `orbitFinset`, `card_orbitFinset_eq_multinomial`.
- §2 Ex. 1 (`main.tex`, lines 122–126): `distinctCount`, `astaizaFinEquiv`,
  `astaizaFinEquiv_lt_iff`.
-/

public section

namespace Papers.arxiv_2605_27214

section MultiplicityVec

variable {α β : Type*} {k m : ℕ}

/-- Multiplicity vector $\mathbf{m}(s) : \alpha \to \mathbb{N}$ of $s \in \mathrm{Sym}\,\alpha\,k$.
-/
def multiplicityVec [DecidableEq α] (s : Sym α k) (a : α) : ℕ := Multiset.count a (s : Multiset α)

/-- Multiset-count unfolding of `multiplicityVec`. -/
theorem multiplicityVec_def [DecidableEq α] (s : Sym α k) (a : α) :
    multiplicityVec s a = Multiset.count a (s : Multiset α) := by rfl

/-- The empty unordered tuple has zero multiplicity everywhere. -/
@[simp, grind =] theorem multiplicityVec_nil [DecidableEq α] (a : α) :
    multiplicityVec (Sym.nil : Sym α 0) a = 0 := by simp [multiplicityVec_def]

/-- Multiplicity of $a$ in `Sym.ofFn f` counts indices $i$ with $f(i) = a$. -/
@[simp, grind =] theorem multiplicityVec_ofFn [DecidableEq α] (f : Fin k → α) (a : α) :
    multiplicityVec (Sym.ofFn f) a = (Finset.univ.filter fun i ↦ f i = a).card := by
  rw [multiplicityVec_def, Sym.count_coe_ofFn]

/-- Adjoining $b$ increments the multiplicity at $b$ by $1$ and leaves other entries unchanged. -/
@[simp, grind =] theorem multiplicityVec_cons [DecidableEq α] (b : α) (s : Sym α k) (a : α) :
    multiplicityVec (b ::ₛ s) a = multiplicityVec s a + if a = b then 1 else 0 := by
  rw [multiplicityVec_def, multiplicityVec_def, Sym.coe_cons, Multiset.count_cons]

/-- Multiplicity of `Sym.replicate k b` is $k$ at $b$ and $0$ elsewhere. -/
@[simp, grind =] theorem multiplicityVec_replicate [DecidableEq α] (k : ℕ) (b a : α) :
    multiplicityVec (Sym.replicate k b) a = if b = a then k else 0 := by
  rw [multiplicityVec_def, Sym.coe_replicate, Multiset.count_replicate]

/-- Appending two unordered tuples adds their multiplicity vectors pointwise. -/
@[simp, grind =] theorem multiplicityVec_append [DecidableEq α] (s : Sym α k) (t : Sym α m)
    (a : α) : multiplicityVec (s.append t) a = multiplicityVec s a + multiplicityVec t a := by
  rw [multiplicityVec_def, multiplicityVec_def, multiplicityVec_def, Sym.coe_append,
    Multiset.count_add]

/-- Mapping an unordered $k$-tuple along an injection preserves multiplicities at image points. -/
theorem multiplicityVec_map_of_injective [DecidableEq α] [DecidableEq β] {g : α → β}
    (hg : Function.Injective g) (s : Sym α k) (a : α) :
    multiplicityVec (Sym.map g s) (g a) = multiplicityVec s a := by
  rw [multiplicityVec_def, multiplicityVec_def, Sym.coe_map,
    Multiset.count_map_eq_count' g (s : Multiset α) hg]

/-- Permuting $s$ by $\sigma$ sends the multiplicity at $a$ to $\sigma(a)$. -/
@[simp, grind =] theorem multiplicityVec_map_perm [DecidableEq α] (σ : Equiv.Perm α) (s : Sym α k)
    (a : α) : multiplicityVec (Sym.map σ s) (σ a) = multiplicityVec s a :=
  multiplicityVec_map_of_injective σ.injective s a

/-- Evaluating `multiplicityVec` on `Sym.map σ s` at $a \in \alpha$ shifts by $\sigma^{-1}$. -/
theorem multiplicityVec_map_perm_apply [DecidableEq α] (σ : Equiv.Perm α) (s : Sym α k) (a : α) :
    multiplicityVec (Sym.map σ s) a = multiplicityVec s (σ⁻¹ a) := by
  conv_lhs => rw [← σ.apply_symm_apply a]
  exact multiplicityVec_map_perm σ s (σ⁻¹ a)

/-- Mapping `Sym.replicate k a` along $f$ gives `Sym.replicate k (f a)`. -/
theorem symMap_replicate (f : α → β) (k : ℕ) (a : α) :
    Sym.map f (Sym.replicate k a) = Sym.replicate k (f a) :=
  Sym.ext <| by rw [Sym.coe_map, Sym.coe_replicate, Sym.coe_replicate, Multiset.map_replicate]

/-- Mapping `Sym.oneEquiv a` along $f$ gives `Sym.oneEquiv (f a)`. -/
theorem symMap_oneEquiv (f : α → β) (a : α) :
    Sym.map f (Sym.oneEquiv a) = Sym.oneEquiv (f a) := Sym.ext (by rfl)

/-- Two unordered $k$-tuples are equal iff they have equal multiplicity at every $a \in \alpha$. -/
theorem ext_multiplicityVec [DecidableEq α] {s t : Sym α k} :
    s = t ↔ ∀ a, multiplicityVec s a = multiplicityVec t a := by
  simp_rw [multiplicityVec_def, ← Multiset.ext, Sym.coe_inj]

/-- The multiplicity-vector map `multiplicityVec` is injective. -/
theorem multiplicityVec_injective [DecidableEq α] :
    Function.Injective (multiplicityVec : Sym α k → α → ℕ) :=
  fun _ _ h ↦ ext_multiplicityVec.mpr (congrFun h)

/-- Multiplicities of $s \in \mathrm{Sym}\,\alpha\,k$ over a `Fintype` sum to $k$. -/
@[simp, grind =] theorem sum_multiplicityVec [Fintype α] [DecidableEq α] (s : Sym α k) :
    ∑ a : α, multiplicityVec s a = k := by
  simp_rw [multiplicityVec_def]
  rw [Multiset.sum_count_eq_card fun a _ ↦ Finset.mem_univ a, Sym.card_coe]

/-- Equivalence between `Sym α k` and `Finset.piAntidiag Finset.univ k`. -/
noncomputable def piAntidiagEquiv [Fintype α] [DecidableEq α] (k : ℕ) :
    Sym α k ≃ ↥(Finset.piAntidiag (Finset.univ : Finset α) k) :=
  (Sym.equivNatSumOfFintype α k).trans <|
    Equiv.subtypeEquivRight fun _ ↦ by simp [Finset.mem_piAntidiag]

/-- `piAntidiagEquiv` evaluates to `multiplicityVec`. -/
@[simp] theorem coe_piAntidiagEquiv_apply [Fintype α] [DecidableEq α] (k : ℕ) (s : Sym α k) :
    ((piAntidiagEquiv (α := α) k s : ↥(Finset.piAntidiag (Finset.univ : Finset α) k)) : α → ℕ) =
      multiplicityVec s := by rfl

end MultiplicityVec

section MonotoneTuple

/-- Equivalence between `Sym (Fin n) k` and `{f : Fin k → Fin n // Monotone f}`. -/
def monotoneTupleEquiv (n k : ℕ) : Sym (Fin n) k ≃ {f : Fin k → Fin n // Monotone f} where
  toFun s :=
    ⟨fun i ↦ ((s : Multiset (Fin n)).sort (· ≤ ·))[i.val]'(by
        rw [Multiset.length_sort, s.card_coe]; exact i.isLt),
      fun i j hij ↦ ((s : Multiset (Fin n)).pairwise_sort (· ≤ ·)).rel_get_of_le
        (a := ⟨i.val, by rw [Multiset.length_sort, s.card_coe]; exact i.isLt⟩)
        (b := ⟨j.val, by rw [Multiset.length_sort, s.card_coe]; exact j.isLt⟩) hij⟩
  invFun f := Sym.ofFn f.val
  left_inv s := by
    apply Sym.ext; rw [Sym.coe_ofFn]
    have hlist : (List.ofFn fun i : Fin k ↦ ((s : Multiset (Fin n)).sort (· ≤ ·))[i.val]'(by
        rw [Multiset.length_sort, s.card_coe]; exact i.isLt)) =
        (s : Multiset (Fin n)).sort (· ≤ ·) :=
      List.ext_getElem (by rw [List.length_ofFn, Multiset.length_sort, s.card_coe]) fun _ _ _ ↦ by
        simp
    rw [hlist, Multiset.sort_eq]
  right_inv := fun ⟨f, hf⟩ ↦ by
    have hms : (List.ofFn f).mergeSort (fun a b ↦ decide (a ≤ b)) = List.ofFn f :=
      List.mergeSort_eq_self _ (List.pairwise_ofFn.mpr fun a b hab ↦ hf hab.le)
    ext i; simp [hms]

/-- Sorted-list indexing formula for `monotoneTupleEquiv`. -/
theorem monotoneTupleEquiv_def (n k : ℕ) (s : Sym (Fin n) k) (i : Fin k) :
    (monotoneTupleEquiv n k s).val i = ((s : Multiset (Fin n)).sort (· ≤ ·))[i.val]'(by
      rw [Multiset.length_sort, s.card_coe]; exact i.isLt) := by rfl

/-- `Sym.ofFn` of the sorted representative of $s$ recovers $s$. -/
@[simp, grind =] theorem ofFn_monotoneTupleEquiv (n k : ℕ) (s : Sym (Fin n) k) :
    Sym.ofFn (monotoneTupleEquiv n k s).val = s := (monotoneTupleEquiv n k).symm_apply_apply s

/-- Inverse of `monotoneTupleEquiv` applies `Sym.ofFn`. -/
@[simp, grind =] theorem monotoneTupleEquiv_symm_apply (n k : ℕ)
    (f : {f : Fin k → Fin n // Monotone f}) :
    (monotoneTupleEquiv n k).symm f = Sym.ofFn f.val := by rfl

/-- On `Sym.ofFn f` for monotone $f$, `monotoneTupleEquiv` returns $f$. -/
@[simp] theorem monotoneTupleEquiv_ofFn_of_monotone {n k : ℕ} {f : Fin k → Fin n}
    (hf : Monotone f) : (monotoneTupleEquiv n k (Sym.ofFn f)).val = f :=
  congrArg Subtype.val ((monotoneTupleEquiv n k).apply_symm_apply ⟨f, hf⟩)

/-- Stars-and-bars cardinality of `Sym (Fin n) k` in the form $\binom{n + k - 1}{k}$. -/
theorem card_sym_fin_eq_choose (n k : ℕ) : Fintype.card (Sym (Fin n) k) = (n + k - 1).choose k := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Stars-and-bars cardinality of `Sym (Fin n) k` for $1 \le n$ as $\binom{k + n - 1}{n - 1}$. -/
theorem card_sym_fin_eq_choose_pred {n k : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Sym (Fin n) k) = (k + n - 1).choose (n - 1) := by
  rw [card_sym_fin_eq_choose, add_comm n k, ← Nat.choose_symm (by omega)]; congr 1; omega

end MonotoneTuple

section OrbitFinset

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- Orbit finset $\mathrm{Orb}(s)$ of ordered tuples $p : \mathrm{Fin}\,k \to \alpha$ representing
$s$. -/
def orbitFinset (s : Sym α k) : Finset (Fin k → α) := Finset.univ.filter fun p ↦ Sym.ofFn p = s

/-- Explicit filter definition of `orbitFinset`. -/
theorem orbitFinset_def (s : Sym α k) :
    orbitFinset s = Finset.univ.filter fun p ↦ Sym.ofFn p = s := by rfl

/-- Membership in `orbitFinset s` holds iff `Sym.ofFn p = s`. -/
@[simp, grind =] theorem mem_orbitFinset {s : Sym α k} {p : Fin k → α} :
    p ∈ orbitFinset s ↔ Sym.ofFn p = s := by simp [orbitFinset_def]

/-- Every unordered $k$-tuple has a nonempty orbit of ordered representatives. -/
theorem orbitFinset_nonempty (s : Sym α k) : (orbitFinset s).Nonempty :=
  let ⟨p, hp⟩ := Sym.ofFn_surjective s; ⟨p, mem_orbitFinset.mpr hp⟩

/-- Right-composing by $\tau \in \mathfrak{S}_k$ preserves membership in `orbitFinset`. -/
theorem mem_orbitFinset_comp_perm_iff (s : Sym α k) (τ : Equiv.Perm (Fin k))
    (p : Fin k → α) : p ∘ τ ∈ orbitFinset s ↔ p ∈ orbitFinset s := by
  rw [mem_orbitFinset, mem_orbitFinset, Sym.ofFn_comp_perm]

/-- Right-composing ordered tuples by $\tau \in \mathfrak{S}_k$ maps `orbitFinset s` onto itself.
-/
@[simp] theorem image_comp_perm_orbitFinset (s : Sym α k) (τ : Equiv.Perm (Fin k)) :
    (orbitFinset s).image (fun p ↦ p ∘ τ) = orbitFinset s := by
  ext p; simp only [Finset.mem_image, mem_orbitFinset]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ (Sym.ofFn_comp_perm τ q).trans hq,
    fun hp ↦ ⟨p ∘ τ.symm, (Sym.ofFn_comp_perm τ.symm p).trans hp, by ext i; simp⟩⟩

/-- Left-composing ordered tuples by $\sigma \in \mathfrak{S}_\alpha$ maps $\mathrm{Orb}(s)$ onto
$\mathrm{Orb}(\mathrm{Sym.map}\,\sigma\,s)$. -/
@[simp] theorem image_perm_comp_orbitFinset (σ : Equiv.Perm α) (s : Sym α k) :
    (orbitFinset s).image (fun p ↦ ⇑σ ∘ p) = orbitFinset (Sym.map σ s) := by
  ext p; simp only [Finset.mem_image, mem_orbitFinset]
  refine ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ hq ▸ (Sym.map_ofFn σ q).symm, fun hp ↦ ⟨⇑σ.symm ∘ p, ?_, ?_⟩⟩
  · apply Sym.map_injective σ.injective; rw [Sym.map_ofFn, ← hp]; ext i; simp
  · ext i; simp

/-- Product of all multiplicity factorials over `Finset.univ` equals `Sym.multiplicityFactorial`. -/
theorem prod_factorial_multiplicityVec (s : Sym α k) :
    (∏ a : α, (multiplicityVec s a).factorial) = Sym.multiplicityFactorial s := by
  rw [Sym.multiplicityFactorial_def]
  refine (Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦ ?_).symm
  rw [Multiset.mem_toFinset] at ha
  rw [multiplicityVec_def, Multiset.count_eq_zero_of_notMem ha, Nat.factorial_zero]

/-- Positivity of the multinomial coefficient $\binom{k}{\mathbf{m}(s)}$. -/
theorem multinomial_multiplicityVec_pos (s : Sym α k) :
    0 < Nat.multinomial Finset.univ (multiplicityVec s) :=
  Nat.multinomial_pos Finset.univ (multiplicityVec s)

/-- Factorial identity $\binom{k}{\mathbf{m}(s)} \prod_{a \in \alpha} m_a(s)! = k!$. -/
theorem multinomial_multiplicityVec_mul_prod_factorial (s : Sym α k) :
    Nat.multinomial Finset.univ (multiplicityVec s) * ∏ a : α, (multiplicityVec s a).factorial =
      k.factorial := by rw [mul_comm, Nat.multinomial_spec, sum_multiplicityVec]

/-- The cardinality of $\mathrm{Orb}(s)$ equals $\binom{k}{\mathbf{m}(s)}$. -/
@[simp, grind =] theorem card_orbitFinset_eq_multinomial (s : Sym α k) :
    (orbitFinset s).card = Nat.multinomial Finset.univ (multiplicityVec s) := by
  obtain ⟨p₀, rfl⟩ := Sym.ofFn_surjective s
  have himg : orbitFinset (Sym.ofFn p₀) =
      Finset.univ.image (fun τ : Equiv.Perm (Fin k) ↦ p₀ ∘ τ) := by
    ext p; simp only [mem_orbitFinset, Finset.mem_image, Finset.mem_univ, true_and]
    rw [eq_comm (a := Sym.ofFn p), Sym.ofFn_eq_ofFn_iff]
  have hfib : ∀ p ∈ orbitFinset (Sym.ofFn p₀),
      (Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦ p₀ ∘ τ = p).card =
        Sym.multiplicityFactorial (Sym.ofFn p₀) := fun p hp ↦ by
    obtain ⟨τ₀, rfl⟩ := Sym.ofFn_eq_ofFn_iff.mp (mem_orbitFinset.mp hp).symm
    rw [← Sym.card_filter_stabilizer_ofFn p₀]
    refine Finset.card_bij (fun τ _ ↦ τ * τ₀⁻¹) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
    · intro τ hτ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact funext fun i ↦ by simpa using congrFun hτ (τ₀⁻¹ i)
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact ⟨σ * τ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ congrFun hσ (τ₀ i)⟩,
        by simp⟩
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = k.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hperm : k.factorial =
      (orbitFinset (Sym.ofFn p₀)).card * Sym.multiplicityFactorial (Sym.ofFn p₀) := by
    rw [← hcard_perm, Finset.card_eq_sum_card_image (fun τ : Equiv.Perm (Fin k) ↦ p₀ ∘ τ), ← himg,
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hspec := multinomial_multiplicityVec_mul_prod_factorial (Sym.ofFn p₀)
  rw [prod_factorial_multiplicityVec] at hspec
  exact Nat.mul_right_cancel (Sym.multiplicityFactorial_pos (Sym.ofFn p₀))
    (hperm.symm.trans hspec.symm)

/-- Permuting $s$ by $\sigma \in \mathfrak{S}_\alpha$ preserves $\binom{k}{\mathbf{m}(s)}$. -/
@[simp, grind =] theorem multinomial_multiplicityVec_map_perm (σ : Equiv.Perm α) (s : Sym α k) :
    Nat.multinomial Finset.univ (multiplicityVec (Sym.map σ s)) =
      Nat.multinomial Finset.univ (multiplicityVec s) := by
  have hinj : Function.Injective (fun p : Fin k → α ↦ ⇑σ ∘ p) :=
    fun p₁ p₂ h ↦ funext fun i ↦ σ.injective (congrFun h i)
  rw [← card_orbitFinset_eq_multinomial, ← card_orbitFinset_eq_multinomial,
    ← image_perm_comp_orbitFinset, Finset.card_image_of_injective _ hinj]

end OrbitFinset

section AstaizaOrder

variable {α : Type*}

/-- Number of distinct elements appearing in $s \in \mathrm{Sym}\,\alpha\,k$. -/
def distinctCount [DecidableEq α] {k : ℕ} (s : Sym α k) : ℕ := (s : Multiset α).toFinset.card

/-- Support-cardinality unfolding of `distinctCount`. -/
theorem distinctCount_def [DecidableEq α] {k : ℕ} (s : Sym α k) :
    distinctCount s = (s : Multiset α).toFinset.card := by rfl

/-- The empty unordered tuple has $0$ distinct elements. -/
@[simp, grind =] theorem distinctCount_nil [DecidableEq α] :
    distinctCount (Sym.nil : Sym α 0) = 0 := by simp [distinctCount_def]

/-- `Sym.replicate k a` has $0$ distinct elements for $k = 0$ and $1$ for $k \ne 0$. -/
@[simp, grind =] theorem distinctCount_replicate [DecidableEq α] (k : ℕ) (a : α) :
    distinctCount (Sym.replicate k a) = if k = 0 then 0 else 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [Subsingleton.elim (Sym.replicate 0 a) Sym.nil, distinctCount_nil, ite_eq_left rfl]
  · simp [distinctCount_def, Sym.coe_replicate, Multiset.toFinset_replicate, hk]

/-- Permuting an unordered tuple preserves `distinctCount`. -/
@[simp, grind =] theorem distinctCount_map_perm [DecidableEq α] {k : ℕ} (σ : Equiv.Perm α)
    (s : Sym α k) : distinctCount (Sym.map σ s) = distinctCount s := by
  rw [distinctCount_def, distinctCount_def, Sym.coe_map, Multiset.toFinset_map,
    Finset.card_image_of_injective _ σ.injective]

private theorem list_lex_cons_cons [LinearOrder α] (a b : α) (l₁ l₂ : List α) :
    List.Lex (· < ·) (a :: l₁) (b :: l₂) ↔ a < b ∨ (a = b ∧ List.Lex (· < ·) l₁ l₂) :=
  ⟨fun | .rel hab => Or.inl hab | .cons ht => Or.inr ⟨rfl, ht⟩,
    fun | Or.inl hab => .rel hab | Or.inr ⟨rfl, ht⟩ => .cons ht⟩

private theorem list_lt_ofFn_iff_pi_lex [LinearOrder α] :
    ∀ {k : ℕ} (f g : Fin k → α),
      List.ofFn f < List.ofFn g ↔ Pi.Lex (β := fun _ : Fin k ↦ α) (· < ·) (· < ·) f g
  | 0, f, g => by simp [Pi.Lex]
  | k + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ]; change List.Lex (· < ·) _ _ ↔ _; rw [list_lex_cons_cons]
    change _ ∨ (_ ∧ List.ofFn (f ∘ Fin.succ) < List.ofFn (g ∘ Fin.succ)) ↔ _
    rw [list_lt_ofFn_iff_pi_lex]; refine ⟨?_, ?_⟩
    · rintro (h0 | ⟨h0eq, i, hi_eq, hi_lt⟩)
      · exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, h0⟩
      · exact ⟨i.succ, fun j hj ↦
          Fin.cases (fun _ ↦ h0eq) (fun j' hj' ↦ hi_eq j' (Fin.succ_lt_succ_iff.mp hj')) j hj,
          hi_lt⟩
    · rintro ⟨i, hi_eq, hi_lt⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exact Or.inl hi_lt
      · exact Or.inr ⟨hi_eq 0 (Fin.succ_pos i'), i',
          fun j' hj' ↦ hi_eq j'.succ (Fin.succ_lt_succ_iff.mpr hj'), hi_lt⟩

private structure AstaizaWrapper (n k : ℕ) where
  val : Sym (Fin n) k
  deriving DecidableEq
private def astaizaWrapperEquiv (n k : ℕ) : Sym (Fin n) k ≃ AstaizaWrapper n k :=
  ⟨AstaizaWrapper.mk, AstaizaWrapper.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
private instance (n k : ℕ) : Fintype (AstaizaWrapper n k) :=
  Fintype.ofEquiv (Sym (Fin n) k) (astaizaWrapperEquiv n k)
private def astaizaKey (n k : ℕ) (x : AstaizaWrapper n k) : ℕ ×ₗ List (Fin n) :=
  toLex (distinctCount x.val, List.ofFn (monotoneTupleEquiv n k x.val).val)
private theorem astaizaKey_injective (n k : ℕ) : Function.Injective (astaizaKey n k) := by
  rintro ⟨s⟩ ⟨t⟩ h; have hfn := List.ofFn_injective (Prod.mk.inj (ofLex_inj.mp h)).2
  exact congrArg AstaizaWrapper.mk ((monotoneTupleEquiv n k).injective (Subtype.ext hfn))
private instance (n k : ℕ) : LinearOrder (AstaizaWrapper n k) :=
  LinearOrder.lift' (astaizaKey n k) (astaizaKey_injective n k)

/-- Canonical enumeration `Sym (Fin n) k ≃ Fin ((n + k - 1).choose k)` for $1 \le n$ ordering
$\mathcal{C}_{n,k}$ first by `distinctCount` and then lexicographically on sorted tuples. -/
def astaizaFinEquiv (n k : ℕ) (hn : 1 ≤ n) : Sym (Fin n) k ≃ Fin ((n + k - 1).choose k) :=
  have hcard : Fintype.card (AstaizaWrapper n k) = (n + k - 1).choose k := by
    rw [Fintype.card_congr (astaizaWrapperEquiv n k).symm, card_sym_fin_eq_choose_pred hn,
      add_comm k n, ← Nat.choose_symm (by omega)]; congr 1; omega
  (astaizaWrapperEquiv n k).trans
    (Fintype.orderIsoFinOfCardEq (AstaizaWrapper n k) hcard).symm.toEquiv

/-- Strict-order characterization of `astaizaFinEquiv`: first by `distinctCount`, breaking ties
lexicographically on nondecreasing tuple representatives. -/
theorem astaizaFinEquiv_lt_iff (n k : ℕ) (hn : 1 ≤ n) (s t : Sym (Fin n) k) :
    astaizaFinEquiv n k hn s < astaizaFinEquiv n k hn t ↔
      distinctCount s < distinctCount t ∨
        (distinctCount s = distinctCount t ∧
          Pi.Lex (β := fun _ : Fin k ↦ Fin n) (· < ·) (· < ·) (monotoneTupleEquiv n k s).val
            (monotoneTupleEquiv n k t).val) := by
  dsimp only [astaizaFinEquiv, Equiv.trans_apply, OrderIso.coe_toEquiv]
  rw [OrderIso.lt_iff_lt]; change astaizaKey n k ⟨s⟩ < astaizaKey n k ⟨t⟩ ↔ _
  rw [astaizaKey, astaizaKey, Prod.Lex.toLex_lt_toLex, list_lt_ofFn_iff_pi_lex]

end AstaizaOrder

end Papers.arxiv_2605_27214
