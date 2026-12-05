module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural and Spectral Properties of Prime Order Element Graph of Finite
   Abelian Groups", arXiv:2603.19669, https://arxiv.org/abs/2603.19669v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19669.MixedEven

/-!
# Mixed Even Groups (General $k$): Orders, Adjacency, $C^{(0)}$, and $C^{(1)}$

First module of the Section 7 general-$k$ analysis of `arXiv:2603.19669v1` (*Structural and
Spectral Properties of Prime Order Element Graph of Finite Abelian Groups*) for
`poeAddGraph (ZMod (2 ^ n₁) × ∀ i : Fin m, ZMod (p i ^ e i))` and its cyclic CRT counterpart
`poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))` (`1 ≤ m`, pairwise distinct odd primes
`p : Fin m → ℕ`, `∀ i, 1 ≤ e i`, `1 ≤ n₁`):

1. **CRT isomorphism, orders & adjacency**: `coprime_two_pow_prod_prime_pow`,
   `mixedEvenAddEquiv`, `poeAddGraph_mixedEvenIso`, element-order splitting, and `2`-edge /
   `p i`-edge adjacency characterizations.
2. **Zero component $C^{(0)}$ & disconnectedness**: `zeroComponentSetGen`, cardinality
   `2 * ∏ i, p i`, isomorphism with `poeAddGraph (ZMod (2 * ∏ i, p i))`, and connectedness iff
   `n₁ = 1 ∧ ∀ i, e i = 1`.
3. **Order-`4` component $C^{(1)}$ (`2 ≤ n₁`)**: unique component `orderFourSetGen` of
   cardinality `2 * ∏ i, p i` containing all elements of orders `4 * ∏ i ∈ s, p i` for all subsets
   `s : Finset (Fin m)` (repairing the truncated singleton list in `POE_GROUP_WISE.tex`, line
   1701).

## Source correspondence

- `POE_GROUP_WISE.tex`, Section 1 lines 85–90 and Section 7 lines 1697–1701.
-/

public section

namespace Papers.arxiv_2603_19669

open SimpleGraph
open scoped Papers.arxiv_2603_19669

/-! ### 1. CRT Isomorphism, Multi-Factor Orders, and Adjacency Characterization -/

section GeneralOrdersAndAdj

/-- Pairwise distinct odd primes raise to pairwise coprime prime powers. -/
theorem pairwise_coprime_odd_prime_pow_gen {m : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j) :
    Pairwise (Function.onFun Nat.Coprime fun i ↦ p i ^ e i) := fun _ _ hij ↦
  Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp _) (hp _)).mpr (hpair hij))

/-- `2 ^ n₁` is coprime to any finite product of odd prime powers. -/
theorem coprime_two_pow_prod_prime_pow {m : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (n₁ : ℕ) :
    Nat.Coprime (2 ^ n₁) (∏ i : Fin m, p i ^ e i) :=
  Nat.Coprime.prod_right fun i _ ↦ coprime_two_pow_prime_pow (hp i) (hp2 i) n₁ (e i)

/-- CRT additive group isomorphism
`ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i) ≃+ ZMod (2 ^ n₁) × ∀ i : Fin m, ZMod (p i ^ e i)`. -/
noncomputable def mixedEvenAddEquiv {m : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (n₁ : ℕ) :
    ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i) ≃+
      ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)) :=
  (ZMod.chineseRemainder (coprime_two_pow_prod_prime_pow p e hp hp2 n₁)).toAddEquiv.trans
    ((AddEquiv.refl (ZMod (2 ^ n₁))).prodCongr
      (ZMod.prodEquivPi (fun i ↦ p i ^ e i)
        (pairwise_coprime_odd_prime_pow_gen p e hp hpair)).toAddEquiv)

@[simp]
theorem mixedEvenAddEquiv_zero {m : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (n₁ : ℕ) : mixedEvenAddEquiv p e hp hp2 hpair n₁ 0 = 0 :=
  map_zero _

/-- CRT graph isomorphism between cyclic and product forms of the mixed-even POE graph. -/
noncomputable def poeAddGraph_mixedEvenIso {m : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (n₁ : ℕ) :
    poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i)) ≃g
      poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :=
  poeAddGraphIsoOfAddEquiv (mixedEvenAddEquiv p e hp hp2 hpair n₁)

@[simp]
theorem poeAddGraph_mixedEvenIso_apply {m : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (n₁ : ℕ) (x : ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i)) :
    poeAddGraph_mixedEvenIso p e hp hp2 hpair n₁ x =
      mixedEvenAddEquiv p e hp hp2 hpair n₁ x :=
  poeAddGraphIsoOfAddEquiv_apply _ x

/-- `poeAddGraph_mixedEvenIso` maps `0` to `0`. -/
theorem poeAddGraph_mixedEvenIso_zero {m : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (n₁ : ℕ) : poeAddGraph_mixedEvenIso p e hp hp2 hpair n₁ 0 = 0 := by
  rw [poeAddGraph_mixedEvenIso_apply, map_zero]

/-- Additive order in `ZMod (2 ^ n₁) × ∀ i : Fin m, ZMod (p i ^ e i)` factors across all
coordinates. -/
theorem addOrderOf_two_pow_prod_pi_prime_pow_eq_mul {m n₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (x : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :
    addOrderOf x = addOrderOf x.1 * ∏ i : Fin m, addOrderOf (x.2 i) := by
  have : ∀ i : Fin m, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have hy_ord : addOrderOf x.2 = ∏ i : Fin m, addOrderOf (x.2 i) :=
    addOrderOf_pi_zmod_eq_prod _ (pairwise_coprime_odd_prime_pow_gen p e hp hpair) x.2
  have hd1 : addOrderOf x.1 ∣ 2 ^ n₁ := by
    simpa [Nat.card_zmod] using addOrderOf_dvd_natCard x.1
  have hd2 : addOrderOf x.2 ∣ ∏ i : Fin m, p i ^ e i := by
    rw [hy_ord]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ by
      simpa [Nat.card_zmod] using addOrderOf_dvd_natCard (x.2 i)
  have hcop : Nat.Coprime (addOrderOf x.1) (addOrderOf x.2) :=
    ((coprime_two_pow_prod_prime_pow p e hp hp2 n₁).coprime_dvd_left hd1).coprime_dvd_right hd2
  have h1 : addOrderOf (AddMonoidHom.inl (ZMod (2 ^ n₁))
      (∀ i : Fin m, ZMod (p i ^ e i)) x.1) = addOrderOf x.1 :=
    addOrderOf_injective _ (fun _ _ h ↦ congrArg Prod.fst h) x.1
  have h2 : addOrderOf (AddMonoidHom.inr (ZMod (2 ^ n₁))
      (∀ i : Fin m, ZMod (p i ^ e i)) x.2) = addOrderOf x.2 :=
    addOrderOf_injective _ (fun _ _ h ↦ congrArg Prod.snd h) x.2
  have hx_eq : x =
      AddMonoidHom.inl (ZMod (2 ^ n₁)) (∀ i : Fin m, ZMod (p i ^ e i)) x.1 +
        AddMonoidHom.inr (ZMod (2 ^ n₁)) (∀ i : Fin m, ZMod (p i ^ e i)) x.2 :=
    Prod.ext (add_zero x.1).symm (zero_add x.2).symm
  nth_rw 1 [hx_eq]
  rw [(AddCommute.all _ _).addOrderOf_add_eq_mul_addOrderOf_of_coprime (by rwa [h1, h2]),
    h1, h2, hy_ord]

/-- Order-splitting characterization for `2 ^ k₁ * ∏ i, p i ^ k₂ i`. -/
theorem addOrderOf_prod_pi_eq_two_pow_mul_prod_iff {m n₁ k₁ : ℕ} (p e k₂ : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (x : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :
    addOrderOf x = 2 ^ k₁ * ∏ i : Fin m, p i ^ k₂ i ↔
      addOrderOf x.1 = 2 ^ k₁ ∧ ∀ i, addOrderOf (x.2 i) = p i ^ k₂ i := by
  refine ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ ↦ by
    rw [addOrderOf_two_pow_prod_pi_prime_pow_eq_mul p e hp hp2 hpair, h1]
    exact congrArg (2 ^ k₁ * ·) (Finset.prod_congr rfl fun i _ ↦ h2 i)⟩
  rw [addOrderOf_two_pow_prod_pi_prime_pow_eq_mul p e hp hp2 hpair] at hx
  obtain ⟨a, _, ha⟩ := exists_addOrderOf_two_pow x.1
  choose b _ hb using fun i ↦ exists_addOrderOf_prime_pow (hp i) (x.2 i)
  have hxb : addOrderOf x.1 * ∏ i : Fin m, addOrderOf (x.2 i) =
      2 ^ a * ∏ i : Fin m, p i ^ b i := by
    rw [ha]; exact congrArg (2 ^ a * ·) (Finset.prod_congr rfl fun i _ ↦ hb i)
  rw [hxb] at hx
  have h2 : 2 ^ a = 2 ^ k₁ := Nat.dvd_antisymm
    ((coprime_two_pow_prod_prime_pow p k₂ hp hp2 a).dvd_of_dvd_mul_right ⟨_, hx.symm⟩)
    ((coprime_two_pow_prod_prime_pow p b hp hp2 k₁).dvd_of_dvd_mul_right ⟨_, hx⟩)
  rw [h2] at hx
  have hprod := Nat.mul_left_cancel (pow_pos two_pos k₁) hx
  have hdvd : ∀ (u v : Fin m → ℕ), (∏ j, p j ^ u j) = (∏ j, p j ^ v j) →
      ∀ i, p i ^ u i ∣ p i ^ v i := fun u v huv i ↦ by
    have hmem : p i ^ u i ∣ p i ^ v i * ∏ j ∈ Finset.univ.erase i, p j ^ v j := by
      rw [Finset.mul_prod_erase Finset.univ (fun j ↦ p j ^ v j) (Finset.mem_univ i), ← huv]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact (Nat.Coprime.prod_right fun j hj ↦ Nat.Coprime.pow _ _
      ((Nat.coprime_primes (hp i) (hp j)).mpr
        (hpair fun hij ↦ (Finset.mem_erase.mp hj).1 hij.symm))).dvd_of_dvd_mul_right hmem
  exact ⟨ha.trans h2, fun i ↦ (hb i).trans
    (Nat.dvd_antisymm (hdvd b k₂ hprod i) (hdvd k₂ b hprod.symm i))⟩

/-- Order-splitting characterization for subset products `2 ^ k₁ * ∏ i ∈ s, p i`. -/
theorem addOrderOf_prod_pi_eq_two_pow_mul_subset_iff {m n₁ k₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (s : Finset (Fin m)) (x : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :
    addOrderOf x = 2 ^ k₁ * ∏ i ∈ s, p i ↔
      addOrderOf x.1 = 2 ^ k₁ ∧ ∀ i, addOrderOf (x.2 i) = if i ∈ s then p i else 1 := by
  classical
  have hfil : Finset.univ.filter (fun i : Fin m ↦ i ∈ s) = s := by ext i; simp
  have hprod : ∏ i ∈ s, p i = ∏ i : Fin m, p i ^ (if i ∈ s then 1 else 0) := by
    nth_rw 1 [← hfil]; rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hprod, addOrderOf_prod_pi_eq_two_pow_mul_prod_iff p e _ hp hp2 hpair]
  refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  by_cases hi : i ∈ s <;> simp [hi]

/-- Characterization of `2`-edges in `poeAddGraph (ZMod (2 ^ n₁) × ∀ i, ZMod (p i ^ e i))`. -/
theorem poeAddGraph_mixedEven_isAddPEdge_two_iff {m n₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn₁ : 1 ≤ n₁) (x y : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :
    IsAddPEdge 2 x y ↔
      x ≠ y ∧ x.1 + y.1 = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) ∧ ∀ i, x.2 i + y.2 i = 0 := by
  rw [isAddPEdge_iff]
  refine and_congr Iff.rfl ?_
  have hiff := addOrderOf_prod_pi_eq_two_pow_mul_prod_iff (n₁ := n₁) (k₁ := 1) p e (fun _ ↦ 0)
    hp hp2 hpair (x + y)
  simp only [pow_one, pow_zero, Finset.prod_const_one, mul_one, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, addOrderOf_eq_two_zmod_two_pow_iff hn₁, AddMonoid.addOrderOf_eq_one_iff] at hiff
  exact hiff

/-- Characterization of `p i`-edges in `poeAddGraph (ZMod (2 ^ n₁) × ∀ i, ZMod (p i ^ e i))`. -/
theorem poeAddGraph_mixedEven_isAddPEdge_prime_iff {m n₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (i : Fin m) (x y : ZMod (2 ^ n₁) × (∀ j : Fin m, ZMod (p j ^ e j))) :
    IsAddPEdge (p i) x y ↔
      x ≠ y ∧ x.1 + y.1 = 0 ∧ addOrderOf (x.2 i + y.2 i) = p i ∧
        ∀ j ≠ i, x.2 j + y.2 j = 0 := by
  classical
  rw [isAddPEdge_iff]
  refine and_congr Iff.rfl ?_
  have hprod : p i = 2 ^ 0 * ∏ j : Fin m, p j ^ (if j = i then 1 else 0) := by
    rw [pow_zero, one_mul, Finset.prod_eq_single i
      (fun j _ hji ↦ by simp [hji]) (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  nth_rw 1 [hprod]
  rw [addOrderOf_prod_pi_eq_two_pow_mul_prod_iff p e _ hp hp2 hpair]
  simp only [pow_zero, AddMonoid.addOrderOf_eq_one_iff, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  refine and_congr Iff.rfl ⟨fun h ↦ ⟨by simpa using h i, fun j hj ↦ by simpa [hj] using h j⟩,
    fun ⟨hi, hj⟩ k ↦ ?_⟩
  by_cases hk : k = i
  · subst hk; simpa using hi
  · simpa [hk, AddMonoid.addOrderOf_eq_one_iff] using hj k hk

/-- Edge decomposition into `2`-edges and `p i`-edges in
`poeAddGraph (ZMod (2 ^ n₁) × ∀ i : Fin m, ZMod (p i ^ e i))`. -/
theorem poeAddGraph_mixedEven_adj_iff_isAddPEdge {m n₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (x y : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :
    (poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))).Adj x y ↔
      IsAddPEdge 2 x y ∨ ∃ i, IsAddPEdge (p i) x y := by
  rw [poeAddGraph_adj]
  refine ⟨fun ⟨hne, hpr⟩ ↦ ?_, ?_⟩
  · have hprod := addOrderOf_two_pow_prod_pi_prime_pow_eq_mul p e hp hp2 hpair (x + y)
    have hdvd : addOrderOf (x + y) ∣ addOrderOf (x + y).1 * ∏ i, addOrderOf ((x + y).2 i) :=
      hprod ▸ dvd_rfl
    rcases hpr.dvd_mul.mp hdvd with h1 | h2
    · obtain ⟨a, _, ha⟩ := exists_addOrderOf_two_pow (x + y).1
      have h2_eq : addOrderOf (x + y) = 2 :=
        (Nat.prime_two.eq_one_or_self_of_dvd _ (hpr.dvd_of_dvd_pow (ha ▸ h1))).resolve_left
          hpr.ne_one
      exact Or.inl ((isAddPEdge_iff 2 x y).mpr ⟨hne, h2_eq⟩)
    · obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp h2
      have hi_pow : addOrderOf (x + y) ∣ p i ^ e i := hi.trans (by
        simpa [Nat.card_zmod] using addOrderOf_dvd_natCard ((x + y).2 i))
      exact Or.inr ⟨i, (isAddPEdge_iff (p i) x y).mpr ⟨hne,
        ((hp i).eq_one_or_self_of_dvd _ (hpr.dvd_of_dvd_pow hi_pow)).resolve_left hpr.ne_one⟩⟩
  · rintro (h | ⟨i, h⟩)
    · rw [isAddPEdge_iff] at h; exact ⟨h.1, by rw [h.2]; exact Nat.prime_two⟩
    · rw [isAddPEdge_iff] at h; exact ⟨h.1, by rw [h.2]; exact hp i⟩

/-- Coordinate adjacency characterization in
`poeAddGraph (ZMod (2 ^ n₁) × ∀ i : Fin m, ZMod (p i ^ e i))`. -/
theorem poeAddGraph_mixedEven_adj_iff {m n₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn₁ : 1 ≤ n₁) (x y : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :
    (poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))).Adj x y ↔
      x ≠ y ∧
        ((x.1 + y.1 = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) ∧ ∀ i, x.2 i + y.2 i = 0) ∨
          ∃ i, x.1 + y.1 = 0 ∧ addOrderOf (x.2 i + y.2 i) = p i ∧
            ∀ j ≠ i, x.2 j + y.2 j = 0) := by
  rw [poeAddGraph_mixedEven_adj_iff_isAddPEdge p e hp hp2 hpair,
    poeAddGraph_mixedEven_isAddPEdge_two_iff p e hp hp2 hpair hn₁]
  simp_rw [poeAddGraph_mixedEven_isAddPEdge_prime_iff p e hp hp2 hpair]
  tauto

end GeneralOrdersAndAdj

/-! ### 2. Zero Component $C^{(0)}$ and Disconnectedness -/

section ZeroComponentAndDisconnected

/-- Zero-component support `{u | 2 • u.1 = 0 ∧ ∀ i, p i • u.2 i = 0}` in
`ZMod (2 ^ n₁) × ∀ i : Fin m, ZMod (p i ^ e i)`. -/
def zeroComponentSetGen {m n₁ : ℕ} (p e : Fin m → ℕ) :
    Set (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :=
  {u | 2 • u.1 = 0 ∧ ∀ i, p i • u.2 i = 0}

@[simp, grind =]
theorem mem_zeroComponentSetGen_iff {m n₁ : ℕ} (p e : Fin m → ℕ)
    (u : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :
    u ∈ zeroComponentSetGen p e ↔ 2 • u.1 = 0 ∧ ∀ i, p i • u.2 i = 0 :=
  Iff.rfl

private def zeroPowHomGen {p n : ℕ} (hn : 1 ≤ n) : ZMod p →+ ZMod (p ^ n) :=
  ZMod.lift p
    ⟨{ toFun := fun m : ℤ ↦ (m : ZMod (p ^ n)) * ((p ^ (n - 1) : ℕ) : ZMod (p ^ n))
       map_zero' := by simp
       map_add' := fun a b ↦ by push_cast; ring }, by
      have h : ((p * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = 0 := by
        rw [← pow_succ', Nat.sub_add_cancel hn, ZMod.natCast_self]
      simpa using h⟩

private lemma zeroPowHomGen_inj {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Function.Injective (zeroPowHomGen (p := p) hn) := by
  rw [zeroPowHomGen, ZMod.lift_injective]
  intro m hm
  have hm' : ((m * (p ^ (n - 1) : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by simpa using hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow] at hm'
  have hpow : (p : ℤ) ^ n = (p : ℤ) ^ (n - 1) * p := by
    norm_cast; rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow, mul_comm m] at hm'
  have hppos : (0 : ℤ) < (p : ℤ) ^ (n - 1) := by exact_mod_cast pow_pos hp.pos (n - 1)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr (Int.dvd_of_mul_dvd_mul_left hppos.ne' hm')

private lemma zeroPowHomGen_surj_nsmul {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {y : ZMod (p ^ n)}
    (hy : p • y = 0) : ∃ a : ZMod p, zeroPowHomGen hn a = y := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdvd : p ^ n ∣ p * y.val := (ZMod.natCast_eq_zero_iff (p * y.val) (p ^ n)).mp <| by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hy
  have hdvd2 : p * p ^ (n - 1) ∣ p * y.val := by rwa [← pow_succ', Nat.sub_add_cancel hn]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd2
  refine ⟨(k : ZMod p), ?_⟩
  have hlift : zeroPowHomGen hn ((k : ℤ) : ZMod p) =
      ((k : ℤ) : ZMod (p ^ n)) * ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
    rw [zeroPowHomGen, ZMod.lift_coe]; rfl
  rw [show (k : ZMod p) = ((k : ℤ) : ZMod p) by simp, hlift]
  have hnat : ((k : ℤ) : ZMod (p ^ n)) * ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) =
      ((p ^ (n - 1) * k : ℕ) : ZMod (p ^ n)) := by push_cast; ring
  rw [hnat, ← hk, ZMod.natCast_zmod_val]

private lemma poeAddGraph_zmod_two_prod_pi_connected {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) :
    (poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i)))).Connected := by
  classical
  have : ∀ i, NeZero (p i) := fun i ↦ ⟨(hp i).ne_zero⟩
  let G := poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i)))
  have hadj01 : G.Adj (0, 0) (1, 0) := by
    rw [poeAddGraph_adj]
    refine ⟨fun h ↦ (by decide : (0 : ZMod 2) ≠ 1) (congrArg Prod.fst h), ?_⟩
    have h2 : (2 : ℕ) • ((1, (0 : ∀ i : Fin m, ZMod (p i))) :
        ZMod 2 × (∀ i : Fin m, ZMod (p i))) = 0 :=
      Prod.ext (by rw [two_nsmul]; exact (by clear * -; decide : (1 + 1 : ZMod 2) = 0))
        (funext fun _ ↦ smul_zero _)
    have hord : addOrderOf ((1, (0 : ∀ i : Fin m, ZMod (p i))) :
        ZMod 2 × (∀ i : Fin m, ZMod (p i))) = 2 :=
      (Nat.prime_two.eq_one_or_self_of_dvd _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2)).resolve_left
        fun h1 ↦ (by decide : (1 : ZMod 2) ≠ 0)
          (congrArg Prod.fst (AddMonoid.addOrderOf_eq_one_iff.mp h1))
    simpa [hord] using Nat.prime_two
  have hreach_supp : ∀ (s : Finset (Fin m)) (a : ZMod 2) (y : ∀ i : Fin m, ZMod (p i)),
      (∀ i, y i ≠ 0 → i ∈ s) → G.Reachable (0, 0) (a, y) := by
    intro s; induction s using Finset.induction with
    | empty =>
      intro a y hy
      have hy0 : y = 0 := funext fun i ↦ by_contra fun h ↦ absurd (hy i h) (Finset.notMem_empty i)
      subst hy0
      rcases (show a = 0 ∨ a = 1 by clear * -; revert a; decide) with rfl | rfl
      · exact Reachable.refl _
      · exact Adj.reachable hadj01
    | @insert i s his ih =>
      intro a y hy
      by_cases hyi : y i = 0
      · exact ih a y fun j hj ↦ (Finset.mem_insert.mp (hy j hj)).elim
          (fun hji ↦ False.elim (hj (hji ▸ hyi))) id
      · let y' : ∀ j : Fin m, ZMod (p j) := Function.update y i 0
        have hy'_supp : ∀ j, (-y') j ≠ 0 → j ∈ s := fun j hj ↦ by
          by_cases hji : j = i
          · subst hji; simp [y'] at hj
          · exact (Finset.mem_insert.mp (hy j fun h0 ↦ hj (by simp [y', hji, h0]))).resolve_left hji
        have haa : a + a = 0 := by clear * -; revert a; decide
        have hp_yi : p i • y i = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
          (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard (y i))
        have hadj : G.Adj (a, -y') (a, y) := by
          rw [poeAddGraph_adj]
          refine ⟨fun h ↦ hyi (by
            have hc := congrFun (congrArg Prod.snd h) i; simp [y'] at hc; exact hc.symm), ?_⟩
          have hsum : (a, -y') + (a, y) = (0, Pi.single i (y i)) := Prod.ext haa (funext fun j ↦ by
            by_cases hji : j = i <;> [subst hji; skip] <;> simp [y', *])
          have hne0 : ((0 : ZMod 2), (Pi.single i (y i) : ∀ j : Fin m, ZMod (p j))) ≠ 0 :=
            fun h ↦ hyi (by simpa using congrFun (congrArg Prod.snd h) i)
          have hps : p i • ((0 : ZMod 2), (Pi.single i (y i) : ∀ j : Fin m, ZMod (p j))) = 0 :=
            Prod.ext (smul_zero (p i)) (funext fun j ↦ by
              by_cases hji : j = i
              · subst hji
                change p j • (Pi.single j (y j) : ∀ k, ZMod (p k)) j = 0
                rw [Pi.single_eq_same]; exact hp_yi
              · change p i • (Pi.single i (y i) : ∀ k, ZMod (p k)) j = 0
                rw [Pi.single_eq_of_ne hji, smul_zero])
          have hord : addOrderOf ((0 : ZMod 2),
              (Pi.single i (y i) : ∀ j : Fin m, ZMod (p j))) = p i :=
            ((hp i).eq_one_or_self_of_dvd _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hps)).resolve_left
              fun h1 ↦ hne0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
          exact hsum ▸ hord ▸ hp i
        exact (ih a (-y') hy'_supp).trans (Adj.reachable hadj)
  exact ⟨fun u v ↦ (hreach_supp Finset.univ u.1 u.2 (fun _ _ ↦ Finset.mem_univ _)).symm.trans
    (hreach_supp Finset.univ v.1 v.2 (fun _ _ ↦ Finset.mem_univ _))⟩

/-- **Zero component $C^{(0)}$ (general-$k$ product form)**: in
`poeAddGraph (ZMod (2 ^ n₁) × ∀ i : Fin m, ZMod (p i ^ e i))`, the connected component of `0`
has support `zeroComponentSetGen p e`, cardinality `2 * ∏ i, p i`, and is isomorphic to
`poeAddGraph (ZMod (2 * ∏ i, p i))`. -/
theorem poeAddGraph_mixedEven_zeroComponent {m n₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn₁ : 1 ≤ n₁) (he : ∀ i, 1 ≤ e i) :
    ((poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0).supp =
        zeroComponentSetGen p e ∧
      Nat.card ((poeAddGraph (ZMod (2 ^ n₁) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0) = 2 * ∏ i : Fin m, p i ∧
      Nonempty (((poeAddGraph (ZMod (2 ^ n₁) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0).toSimpleGraph ≃g
        poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i)))) ∧
      Nonempty (((poeAddGraph (ZMod (2 ^ n₁) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0).toSimpleGraph ≃g
        poeAddGraph (ZMod (2 * ∏ i : Fin m, p i))) := by
  have : ∀ i, NeZero (p i) := fun i ↦ ⟨(hp i).ne_zero⟩
  let G := poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))
  let S := zeroComponentSetGen (n₁ := n₁) p e
  have hclosed : ∀ ⦃u v : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))⦄,
      u ∈ S → G.Adj u v → v ∈ S := by
    rintro u v ⟨hu1, hu2⟩ hadj
    rw [poeAddGraph_mixedEven_adj_iff p e hp hp2 hpair hn₁] at hadj
    rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨i, h1, h2, hj⟩⟩
    · have hc1 : 2 • ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp
          (by rw [(addOrderOf_eq_two_zmod_two_pow_iff hn₁ _).mpr rfl])
      have hv1 : 2 • v.1 = 0 := by
        have : 2 • (u.1 + v.1) = 0 := h1 ▸ hc1
        rwa [nsmul_add, hu1, zero_add] at this
      exact ⟨hv1, fun j ↦ by rw [eq_neg_of_add_eq_zero_right (h2 j), smul_neg, hu2 j, neg_zero]⟩
    · refine ⟨by rw [eq_neg_of_add_eq_zero_right h1, smul_neg, hu1, neg_zero], fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji
        have hpv : p j • (u.2 j + v.2 j) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h2])
        rwa [nsmul_add, hu2 j, zero_add] at hpv
      · rw [eq_neg_of_add_eq_zero_right (hj j hji), smul_neg, hu2 j, neg_zero]
  let φ : (ZMod 2 × (∀ i : Fin m, ZMod (p i))) →+
      (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :=
    (zeroPowHomGen hn₁).prodMap
      { toFun := fun a i ↦ zeroPowHomGen (he i) (a i)
        map_zero' := funext fun i ↦ map_zero _
        map_add' := fun a b ↦ funext fun i ↦ map_add _ (a i) (b i) }
  have hφ_inj : Function.Injective φ := fun a b hab ↦ Prod.ext
    (zeroPowHomGen_inj Nat.prime_two hn₁ (congrArg Prod.fst hab))
    (funext fun i ↦ zeroPowHomGen_inj (hp i) (he i) (congrFun (congrArg Prod.snd hab) i))
  have hφ_range : ∀ x, (∃ a, φ a = x) ↔ x ∈ S := fun x ↦ by
    refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ ⟨?_, fun i ↦ ?_⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    · have ha1 : 2 • a.1 = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
        (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard a.1)
      change 2 • zeroPowHomGen hn₁ a.1 = 0; rw [← map_nsmul, ha1, map_zero]
    · have ha2 : p i • a.2 i = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
        (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard (a.2 i))
      change p i • zeroPowHomGen (he i) (a.2 i) = 0; rw [← map_nsmul, ha2, map_zero]
    · obtain ⟨a1, ha1⟩ := zeroPowHomGen_surj_nsmul Nat.prime_two hn₁ hx1
      choose a2 ha2 using fun i ↦ zeroPowHomGen_surj_nsmul (hp i) (he i) (hx2 i)
      exact ⟨(a1, a2), Prod.ext ha1 (funext ha2)⟩
  let eInd : poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i))) ≃g G.induce S :=
    { toEquiv := Equiv.ofBijective (fun a ↦ ⟨φ a, (hφ_range (φ a)).mp ⟨a, rfl⟩⟩)
        ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
          obtain ⟨a, ha⟩ := (hφ_range y).mpr hy; exact ⟨a, Subtype.ext ha⟩⟩
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj (φ a) (φ b) ↔ (poeAddGraph _).Adj a b
        rw [poeAddGraph_adj, poeAddGraph_adj, hφ_inj.ne_iff, ← map_add,
          addOrderOf_injective φ hφ_inj (a + b)] }
  have hconn : (G.induce S).Connected :=
    { preconnected := fun a b ↦ by
        simpa using ((poeAddGraph_zmod_two_prod_pi_connected p hp).preconnected
          (eInd.symm a) (eInd.symm b)).map eInd.toHom
      nonempty := ⟨⟨0, by simp [S]⟩⟩ }
  have h0S : (0 : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) ∈ S :=
    ⟨smul_zero 2, fun i ↦ smul_zero (p i)⟩
  have hisoProd := (connectedComponentToSimpleGraphIsoOfClosed hconn hclosed h0S).trans eInd.symm
  have hcop2p : Nat.Coprime 2 (∏ i : Fin m, p i) := by
    simpa using coprime_two_pow_prod_prime_pow p (fun _ ↦ 1) hp hp2 1
  have hpair1 : Pairwise (Function.onFun Nat.Coprime p) := fun _ _ hij ↦
    (Nat.coprime_primes (hp _) (hp _)).mpr (hpair hij)
  let eZMod : poeAddGraph (ZMod (2 * ∏ i : Fin m, p i)) ≃g
      poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i))) :=
    poeAddGraphIsoOfAddEquiv ((ZMod.chineseRemainder hcop2p).toAddEquiv.trans
      ((AddEquiv.refl (ZMod 2)).prodCongr (ZMod.prodEquivPi p hpair1).toAddEquiv))
  have hcard : Nat.card (G.connectedComponentMk 0) = 2 * ∏ i : Fin m, p i := by
    rw [Nat.card_congr hisoProd.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_pi]; simp [ZMod.card]
  exact ⟨connectedComponent_supp_eq_of_closed hconn hclosed h0S, hcard, ⟨hisoProd⟩,
    ⟨hisoProd.trans eZMod.symm⟩⟩

/-- Connectedness characterization: `poeAddGraph (ZMod (2 ^ n₁) × ∀ i, ZMod (p i ^ e i))` is
connected iff `n₁ = 1 ∧ ∀ i, e i = 1`. -/
theorem poeAddGraph_mixedEven_connected_iff {m n₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn₁ : 1 ≤ n₁) (he : ∀ i, 1 ≤ e i) :
    (poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))).Connected ↔
      n₁ = 1 ∧ ∀ i, e i = 1 := by
  let G := poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))
  have hzero := poeAddGraph_mixedEven_zeroComponent (n₁ := n₁) p e hp hp2 hpair hn₁ he
  refine ⟨fun hconn ↦ ?_, fun ⟨hn1_eq, he1⟩ ↦ ?_⟩
  · have h1 : n₁ = 1 := by
      by_contra hne; have hge : 2 ≤ n₁ := by omega
      have hmem : ((1 : ZMod (2 ^ n₁)), (0 : ∀ i : Fin m, ZMod (p i ^ e i))) ∈
          (G.connectedComponentMk 0).supp :=
        (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound (hconn 0 _).symm)
      rw [hzero.1] at hmem
      have hz : ((2 : ℕ) : ZMod (2 ^ n₁)) = 0 := by simpa [nsmul_eq_mul] using hmem.1
      rw [ZMod.natCast_eq_zero_iff] at hz
      have h4 : 4 ≤ 2 ^ n₁ := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hge)
      have hle : 2 ^ n₁ ≤ 2 := Nat.le_of_dvd (by omega) hz
      omega
    refine ⟨h1, fun i₀ ↦ ?_⟩
    by_contra hne; have hge : 2 ≤ e i₀ := by have := he i₀; omega
    have hmem : ((0 : ZMod (2 ^ n₁)), (Pi.single i₀ 1 : ∀ i : Fin m, ZMod (p i ^ e i))) ∈
        (G.connectedComponentMk 0).supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound (hconn 0 _).symm)
    rw [hzero.1] at hmem
    have hz : ((p i₀ : ℕ) : ZMod (p i₀ ^ e i₀)) = 0 := by simpa [nsmul_eq_mul] using hmem.2 i₀
    rw [ZMod.natCast_eq_zero_iff] at hz
    have hle : p i₀ ^ e i₀ ≤ p i₀ := Nat.le_of_dvd (hp i₀).pos hz
    have hpow : p i₀ ^ 2 ≤ p i₀ ^ e i₀ := Nat.pow_le_pow_right (hp i₀).pos hge
    have hgt1 : 1 < p i₀ := (hp i₀).one_lt; nlinarith
  · subst hn1_eq
    have hmem_all : ∀ z : ZMod (2 ^ 1) × (∀ i : Fin m, ZMod (p i ^ e i)),
        z ∈ zeroComponentSetGen p e := fun z ↦ ⟨by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
      simpa [Nat.card_zmod] using addOrderOf_dvd_natCard z.1, fun i ↦ by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
      have hd := addOrderOf_dvd_natCard (z.2 i)
      rw [Nat.card_zmod] at hd; exact hd.trans (dvd_of_eq (by rw [he1 i, pow_one]))⟩
    exact ⟨fun x y ↦ (G.connectedComponentMk 0).reachable_of_mem_supp
      (hzero.1 ▸ hmem_all x) (hzero.1 ▸ hmem_all y)⟩

/-- Disconnectedness of `poeAddGraph (ZMod (2 ^ n₁) × ∀ i, ZMod (p i ^ e i))` when
`2 ≤ n₁ ∨ ∃ i, 2 ≤ e i`. -/
theorem poeAddGraph_mixedEven_not_connected {m n₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn₁ : 1 ≤ n₁) (he : ∀ i, 1 ≤ e i) (hgt : 2 ≤ n₁ ∨ ∃ i, 2 ≤ e i) :
    ¬ (poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))).Connected := by
  rw [poeAddGraph_mixedEven_connected_iff p e hp hp2 hpair hn₁ he]
  rintro ⟨rfl, he1⟩
  rcases hgt with h | ⟨i, _⟩ <;> [omega; exact absurd (he1 i) (by omega)]

/-- Cyclic CRT form of the zero component $C^{(0)}$. -/
theorem poeAddGraph_mixedEven_zmod_zeroComponent {m n₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn₁ : 1 ≤ n₁) (he : ∀ i, 1 ≤ e i) :
    Nat.card ((poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).connectedComponentMk 0) =
        2 * ∏ i : Fin m, p i ∧
      Nonempty (((poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).connectedComponentMk
        0).toSimpleGraph ≃g poeAddGraph (ZMod (2 * ∏ i : Fin m, p i))) := by
  let H := poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))
  let G := poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))
  let eG : H ≃g G := poeAddGraph_mixedEvenIso p e hp hp2 hpair n₁
  have he0 : eG 0 = 0 := poeAddGraph_mixedEvenIso_zero p e hp hp2 hpair n₁
  have hs0 : eG.symm 0 = 0 := by rw [← he0, eG.symm_apply_apply]
  let iso0 : (H.connectedComponentMk 0).toSimpleGraph ≃g (G.connectedComponentMk 0).toSimpleGraph :=
    { toEquiv :=
        { toFun := fun ⟨u, hu⟩ ↦ ⟨eG u, by
            change u ∈ (H.connectedComponentMk 0).supp at hu
            change eG u ∈ (G.connectedComponentMk 0).supp
            rw [ConnectedComponent.mem_supp_iff] at hu ⊢
            simpa [he0] using congrArg (ConnectedComponent.map eG.toHom) hu⟩
          invFun := fun ⟨v, hv⟩ ↦ ⟨eG.symm v, by
            change v ∈ (G.connectedComponentMk 0).supp at hv
            change eG.symm v ∈ (H.connectedComponentMk 0).supp
            rw [ConnectedComponent.mem_supp_iff] at hv ⊢
            simpa [hs0] using congrArg (ConnectedComponent.map eG.symm.toHom) hv⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eG.left_inv _)
          right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eG.right_inv _) }
      map_rel_iff' := fun {_ _} ↦ eG.map_rel_iff }
  have hzero := poeAddGraph_mixedEven_zeroComponent (n₁ := n₁) p e hp hp2 hpair hn₁ he
  obtain ⟨hiso⟩ := hzero.2.2.2
  exact ⟨by rw [Nat.card_congr iso0.toEquiv, hzero.2.1], ⟨iso0.trans hiso⟩⟩

/-- Cyclic CRT form of disconnectedness when `2 ≤ n₁ ∨ ∃ i, 2 ≤ e i`. -/
theorem poeAddGraph_mixedEven_zmod_not_connected {m n₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn₁ : 1 ≤ n₁) (he : ∀ i, 1 ≤ e i) (hgt : 2 ≤ n₁ ∨ ∃ i, 2 ≤ e i) :
    ¬ (poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).Connected := by
  intro hconn
  let eG := poeAddGraph_mixedEvenIso p e hp hp2 hpair n₁
  exact poeAddGraph_mixedEven_not_connected p e hp hp2 hpair hn₁ he hgt
    ⟨fun x y ↦ by simpa using (hconn.preconnected (eG.symm x) (eG.symm y)).map eG.toHom⟩

end ZeroComponentAndDisconnected

/-! ### 3. Order-`4` Component $C^{(1)}$ (`2 ≤ n₁`) -/

section OrderFourComponent

/-- Support of the order-`4` component $C^{(1)}$:
`{u | addOrderOf u.1 = 4 ∧ ∀ i, p i • u.2 i = 0}`. -/
def orderFourSetGen {m n₁ : ℕ} (p e : Fin m → ℕ) :
    Set (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :=
  {u | addOrderOf u.1 = 4 ∧ ∀ i, p i • u.2 i = 0}

@[simp, grind =]
theorem mem_orderFourSetGen_iff {m n₁ : ℕ} (p e : Fin m → ℕ)
    (u : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :
    u ∈ orderFourSetGen p e ↔ addOrderOf u.1 = 4 ∧ ∀ i, p i • u.2 i = 0 :=
  Iff.rfl

/-- Characterization of `orderFourSetGen` as all elements of order `4 * ∏ i ∈ s, p i` across all
subsets `s : Finset (Fin m)` (repairing the truncated singleton list in `POE_GROUP_WISE.tex`, line
1701). -/
theorem mem_orderFourSetGen_iff_exists_subset {m n₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (u : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :
    u ∈ orderFourSetGen p e ↔ ∃ s : Finset (Fin m), addOrderOf u = 4 * ∏ i ∈ s, p i := by
  classical
  constructor
  · rintro ⟨hu1, hu2⟩
    let s : Finset (Fin m) := Finset.univ.filter fun i ↦ u.2 i ≠ 0
    refine ⟨s, ?_⟩
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      addOrderOf_prod_pi_eq_two_pow_mul_subset_iff p e hp hp2 hpair s u]
    refine ⟨by simpa using hu1, fun i ↦ ?_⟩
    by_cases hi : u.2 i = 0
    · simp [s, hi]
    · simp [s, hi, (addOrderOf_eq_prime_iff_zmod (hp i) (u.2 i)).mpr ⟨hi, hu2 i⟩]
  · rintro ⟨s, hs⟩
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      addOrderOf_prod_pi_eq_two_pow_mul_subset_iff p e hp hp2 hpair s u] at hs
    refine ⟨by simpa using hs.1, fun i ↦ ?_⟩
    by_cases hi : i ∈ s
    · have h := hs.2 i; simp only [hi, ↓reduceIte] at h
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h])
    · have h := hs.2 i; simp only [hi, ↓reduceIte] at h
      rw [AddMonoid.addOrderOf_eq_one_iff.mp h, smul_zero]

private lemma orderFourSetGen_closed {m n₁ : ℕ} (p e : Fin m → ℕ) (hp : ∀ i, (p i).Prime)
    (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j) (hn₁ : 2 ≤ n₁) :
    ∀ ⦃u v : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))⦄,
      u ∈ orderFourSetGen p e →
      (poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))).Adj u v →
      v ∈ orderFourSetGen p e := by
  rintro u v ⟨hu1, hu2⟩ hadj
  rw [poeAddGraph_mixedEven_adj_iff p e hp hp2 hpair (by omega)] at hadj
  rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨i, h1, h2, hj⟩⟩
  · have hv1 : v.1 = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) - u.1 := eq_sub_of_add_eq' h1
    exact ⟨hv1 ▸ (order_two_add_eq_order_self (by omega) le_rfl hu1).2,
      fun j ↦ by rw [eq_neg_of_add_eq_zero_right (h2 j), smul_neg, hu2 j, neg_zero]⟩
  · refine ⟨by rw [eq_neg_of_add_eq_zero_right h1, addOrderOf_neg, hu1], fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      have hpv : p j • (u.2 j + v.2 j) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h2])
      rwa [nsmul_add, hu2 j, zero_add] at hpv
    · rw [eq_neg_of_add_eq_zero_right (hj j hji), smul_neg, hu2 j, neg_zero]

private lemma orderFourSetGen_connected {m n₁ : ℕ} (hm : 1 ≤ m) (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn₁ : 2 ≤ n₁) (he : ∀ i, 1 ≤ e i) :
    ((poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))).induce
      (orderFourSetGen p e)).Connected := by
  classical
  let G := poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))
  let S₁ := orderFourSetGen (n₁ := n₁) p e
  let a : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 2) : ℕ) : ZMod (2 ^ n₁))
  have ha4 : addOrderOf a = 4 := (addOrderOf_eq_four_zmod_two_pow_iff hn₁ a).mpr (Or.inl rfl)
  have hna4 : addOrderOf (-a) = 4 := by rw [addOrderOf_neg]; exact ha4
  have ha_ne_na : a ≠ -a := fun h ↦ by
    have h2 : 2 • a = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h
    have hd := ha4 ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2; omega
  have ha_mem : (a, (0 : ∀ i : Fin m, ZMod (p i ^ e i))) ∈ S₁ := ⟨ha4, fun _ ↦ smul_zero _⟩
  have hna_mem : (-a, (0 : ∀ i : Fin m, ZMod (p i ^ e i))) ∈ S₁ := ⟨hna4, fun _ ↦ smul_zero _⟩
  have hwalk_a_na : (G.induce S₁).Reachable ⟨(a, 0), ha_mem⟩ ⟨(-a, 0), hna_mem⟩ := by
    let i₀ : Fin m := ⟨0, hm⟩
    let w₀ : ZMod (p i₀ ^ e i₀) := ((p i₀ ^ (e i₀ - 1) : ℕ) : ZMod (p i₀ ^ e i₀))
    have hw₀_ord : addOrderOf w₀ = p i₀ := by
      dsimp [w₀]
      rw [ZMod.addOrderOf_coe _ (pow_ne_zero (e i₀) (hp i₀).ne_zero),
        Nat.gcd_eq_right (Nat.pow_dvd_pow (p i₀) (Nat.sub_le (e i₀) 1)),
        show p i₀ ^ e i₀ = p i₀ ^ (e i₀ - 1) * p i₀ by
          rw [← pow_succ, Nat.sub_add_cancel (he i₀)],
        Nat.mul_div_cancel_left _ (pow_pos (hp i₀).pos _)]
    have hw₀_ne : w₀ ≠ 0 := fun h ↦
      (hp i₀).ne_one (by rw [h, addOrderOf_zero] at hw₀_ord; exact hw₀_ord.symm)
    have hpi_smul : ∀ j : Fin m, p j • (Pi.single i₀ w₀ : ∀ k, ZMod (p k ^ e k)) j = 0 :=
      fun j ↦ by
        by_cases h : j = i₀
        · subst h; rw [Pi.single_eq_same]
          exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw₀_ord])
        · rw [Pi.single_eq_of_ne h, smul_zero]
    have h1 : (G.induce S₁).Adj ⟨(a, 0), ha_mem⟩ ⟨(-a, Pi.single i₀ w₀), hna4, hpi_smul⟩ := by
      change G.Adj (a, 0) (-a, Pi.single i₀ w₀)
      rw [poeAddGraph_mixedEven_adj_iff p e hp hp2 hpair (by omega)]
      exact ⟨fun h ↦ hw₀_ne (by simpa using congrFun (congrArg Prod.snd h).symm i₀),
        Or.inr ⟨i₀, add_neg_cancel a, by simpa using hw₀_ord, fun j hj ↦ by simp [hj]⟩⟩
    have h2 : (G.induce S₁).Adj ⟨(-a, Pi.single i₀ w₀), hna4, hpi_smul⟩
        ⟨(a, Pi.single i₀ w₀), ha4, hpi_smul⟩ := by
      change G.Adj (-a, Pi.single i₀ w₀) (a, Pi.single i₀ w₀)
      rw [poeAddGraph_mixedEven_adj_iff p e hp hp2 hpair (by omega)]
      refine ⟨fun h ↦ ha_ne_na (congrArg Prod.fst h).symm, Or.inr ⟨i₀, neg_add_cancel a, ?_,
        fun j hj ↦ by simp [hj]⟩⟩
      simpa [← two_nsmul] using addOrderOf_two_nsmul_of_prime (hp i₀) (hp2 i₀) hw₀_ord
    have h3 : (G.induce S₁).Adj ⟨(a, Pi.single i₀ w₀), ha4, hpi_smul⟩ ⟨(-a, 0), hna_mem⟩ := by
      change G.Adj (a, Pi.single i₀ w₀) (-a, 0)
      rw [poeAddGraph_mixedEven_adj_iff p e hp hp2 hpair (by omega)]
      exact ⟨fun h ↦ hw₀_ne (by simpa using congrFun (congrArg Prod.snd h) i₀),
        Or.inr ⟨i₀, add_neg_cancel a, by simpa using hw₀_ord, fun j hj ↦ by simp [hj]⟩⟩
    exact (Adj.reachable h1).trans ((Adj.reachable h2).trans (Adj.reachable h3))
  have hreach_supp : ∀ (s : Finset (Fin m)) (z₁ : ZMod (2 ^ n₁))
      (z₂ : ∀ i : Fin m, ZMod (p i ^ e i)) (hz₁ : addOrderOf z₁ = 4)
      (hz₂ : ∀ i, p i • z₂ i = 0) (hs : ∀ i, z₂ i ≠ 0 → i ∈ s),
      (G.induce S₁).Reachable ⟨(a, 0), ha_mem⟩ ⟨(z₁, z₂), hz₁, hz₂⟩ := by
    intro s; induction s using Finset.induction with
    | empty =>
      intro z₁ z₂ hz₁ hz₂ hs
      have hz0 : z₂ = 0 := funext fun i ↦ by_contra fun h ↦ absurd (hs i h) (Finset.notMem_empty i)
      subst hz0
      rcases (addOrderOf_eq_four_zmod_two_pow_iff hn₁ z₁).mp hz₁ with rfl | rfl <;>
        [exact Reachable.refl _; exact hwalk_a_na]
    | @insert i s his ih =>
      intro z₁ z₂ hz₁ hz₂ hs
      by_cases hzi : z₂ i = 0
      · exact ih z₁ z₂ hz₁ hz₂ fun j hj ↦ (Finset.mem_insert.mp (hs j hj)).elim
          (fun hji ↦ False.elim (hj (hji ▸ hzi))) id
      · let z₂' : ∀ j : Fin m, ZMod (p j ^ e j) := Function.update z₂ i 0
        have hz₂' : ∀ j, p j • (-z₂') j = 0 := fun j ↦ by
          by_cases hji : j = i <;> [subst hji; skip] <;> simp [z₂', *]
        have hz₂'_supp : ∀ j, (-z₂') j ≠ 0 → j ∈ s := fun j hj ↦ by
          by_cases hji : j = i
          · subst hji; simp [z₂'] at hj
          · exact (Finset.mem_insert.mp (hs j fun h0 ↦
              hj (by simp [z₂', hji, h0]))).resolve_left hji
        have hnz1 : addOrderOf (-z₁) = 4 := by rw [addOrderOf_neg]; exact hz₁
        have hadj : (G.induce S₁).Adj ⟨(-z₁, -z₂'), hnz1, hz₂'⟩ ⟨(z₁, z₂), hz₁, hz₂⟩ := by
          change G.Adj (-z₁, -z₂') (z₁, z₂)
          rw [poeAddGraph_mixedEven_adj_iff p e hp hp2 hpair (by omega)]
          refine ⟨fun h ↦ hzi ?_, Or.inr ⟨i, neg_add_cancel z₁, ?_, fun j hj ↦ by simp [z₂', hj]⟩⟩
          · have hc := congrFun (congrArg Prod.snd h) i; simp [z₂'] at hc; exact hc.symm
          · dsimp; rw [show z₂' i = 0 from Function.update_self i 0 z₂, neg_zero, zero_add]
            exact (addOrderOf_eq_prime_iff_zmod (hp i) (z₂ i)).mpr ⟨hzi, hz₂ i⟩
        exact (ih (-z₁) (-z₂') hnz1 hz₂' hz₂'_supp).trans (Adj.reachable hadj)
  exact { preconnected := fun u v ↦ (hreach_supp Finset.univ u.1.1 u.1.2 u.2.1 u.2.2
            (fun _ _ ↦ Finset.mem_univ _)).symm.trans
            (hreach_supp Finset.univ v.1.1 v.1.2 v.2.1 v.2.2 (fun _ _ ↦ Finset.mem_univ _))
          nonempty := ⟨⟨(a, 0), ha_mem⟩⟩ }

private lemma orderFourSetGen_card {m n₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hn₁ : 2 ≤ n₁) (he : ∀ i, 1 ≤ e i) :
    Nat.card {u : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)) // u ∈ orderFourSetGen p e} =
      2 * ∏ i : Fin m, p i := by
  classical
  have : ∀ i : Fin m, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpi : (Finset.univ.filter fun u : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)) ↦
        u ∈ orderFourSetGen p e) =
      (Finset.univ.filter fun a : ZMod (2 ^ n₁) ↦ addOrderOf a = 4) ×ˢ
        (Fintype.piFinset fun i : Fin m ↦
          Finset.univ.filter fun b : ZMod (p i ^ e i) ↦ p i • b = 0) := by
    ext ⟨a, b⟩; simp [orderFourSetGen, Fintype.mem_piFinset]
  have hdvd4 : 4 ∣ 2 ^ n₁ := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 2 hn₁
  rw [hpi, Finset.card_product, card_filter_addOrderOf_zmod_eq_totient hdvd4,
    show Nat.totient 4 = 2 by decide, Fintype.card_piFinset]
  refine congrArg (2 * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
  have : Fact (p i).Prime := ⟨hp i⟩
  simpa using card_filter_prime_pow_nsmul_eq_zero_zmod (p := p i) (n := e i) (k := 1) (he i)

/-- **Unique order-`4` component $C^{(1)}$ (`2 ≤ n₁`, `1 ≤ m`)**: `orderFourSetGen p e` forms a
single connected component of cardinality `2 * ∏ i, p i`, consisting precisely of all elements of
order `4 * ∏ i ∈ s, p i` (`s : Finset (Fin m)`). -/
theorem poeAddGraph_mixedEven_order_four_component {m n₁ : ℕ} (hm : 1 ≤ m) (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn₁ : 2 ≤ n₁) (he : ∀ i, 1 ≤ e i) :
    (∀ x ∈ orderFourSetGen p e, ((poeAddGraph (ZMod (2 ^ n₁) ×
        (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk x).supp = orderFourSetGen p e ∧
        Nat.card ((poeAddGraph (ZMod (2 ^ n₁) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk x) = 2 * ∏ i : Fin m, p i) ∧
      Nat.card {c : (poeAddGraph (ZMod (2 ^ n₁) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).ConnectedComponent //
        ∃ x ∈ orderFourSetGen p e,
          (poeAddGraph (ZMod (2 ^ n₁) ×
            (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk x = c} = 1 := by
  classical
  let G := poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))
  let S₁ := orderFourSetGen (n₁ := n₁) p e
  have hclosed := orderFourSetGen_closed p e hp hp2 hpair hn₁
  have hconn := orderFourSetGen_connected hm p e hp hp2 hpair hn₁ he
  have hcardS₁ := orderFourSetGen_card p e hp hn₁ he
  have hprop : ∀ x ∈ S₁, (G.connectedComponentMk x).supp = S₁ ∧
      Nat.card (G.connectedComponentMk x) = 2 * ∏ i : Fin m, p i := fun x hx ↦ by
    have hsupp := connectedComponent_supp_eq_of_closed hconn hclosed hx
    exact ⟨hsupp, hcardS₁ ▸ Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ by
      change z ∈ (G.connectedComponentMk x).supp ↔ z ∈ S₁; rw [hsupp])⟩
  obtain ⟨⟨x₀, hx₀⟩⟩ := hconn.nonempty
  have hunique : Unique {c : G.ConnectedComponent // ∃ x ∈ S₁, G.connectedComponentMk x = c} :=
    ⟨⟨⟨G.connectedComponentMk x₀, x₀, hx₀, rfl⟩⟩, fun ⟨c, x, hx, hc⟩ ↦ Subtype.ext <| by
      change c = G.connectedComponentMk x₀
      rw [← hc, ← ConnectedComponent.mem_supp_iff, (hprop x₀ hx₀).1]; exact hx⟩
  exact ⟨hprop, Nat.card_unique⟩

end OrderFourComponent

end Papers.arxiv_2603_19669
