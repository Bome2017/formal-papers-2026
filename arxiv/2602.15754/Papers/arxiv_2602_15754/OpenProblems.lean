module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, "Power monoids and
   their arithmetic: a survey", arXiv:2602.15754, https://arxiv.org/abs/2602.15754. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2602_15754.PowerMonoidOrderAndQuarks

/-!
# Open Problems, Conjectures, and Arithmetic Reductions (Sections 1 and 5)

Isomorphism questions from Section 1 (`ques:tamura-shafer-iso-problem`, `ques:BG-like-for-monoids`)
and all open conjectures, questions, and proved structural bounds from Section 5 (`sec_05.tex`) of
Salvatore Tringali, *Power monoids and their arithmetic: a survey* (`arXiv:2602.15754`).
-/

@[expose] public section

namespace Papers.arxiv_2602_15754

open scoped Pointwise

/-! ### Section 1 Isomorphism Problems -/

/-- **Question 1.1(1) (`ques:tamura-shafer-iso-problem`)**: Tamura–Shafer isomorphism problem for
large power semigroups $\mathcal{P}(H) \simeq^* \mathcal{P}(K) \iff H \simeq^* K$. -/
def TamuraShaferLargeIsoProblem (C : Set (Σ S : Type, Semigroup S)) : Prop :=
  ∀ (H K : Type) [Semigroup H] [Semigroup K], ⟨H, ‹_›⟩ ∈ C → ⟨K, ‹_›⟩ ∈ C →
    Nonempty (PowerSemigroup H ≃* PowerSemigroup K) ↔ Nonempty (H ≃* K)

/-- **Question 1.1(2) (`ques:tamura-shafer-iso-problem`)**: Tamura–Shafer isomorphism problem for
finitary power semigroups $\mathcal{P}_{\mathrm{fin}}(H) \simeq^*
\mathcal{P}_{\mathrm{fin}}(K) \iff H \simeq^* K$. -/
def TamuraShaferFinitaryIsoProblem (C : Set (Σ S : Type, Semigroup S)) : Prop :=
  ∀ (H K : Type) [Semigroup H] [Semigroup K], ⟨H, ‹_›⟩ ∈ C → ⟨K, ‹_›⟩ ∈ C →
    Nonempty (FinPowerSemigroup H ≃* FinPowerSemigroup K) ↔ Nonempty (H ≃* K)

/-- **Question 1.2 (`ques:BG-like-for-monoids`)**: Bienvenu–Geroldinger-type isomorphism problem
for reduced finitary power monoids $\mathcal{P}_{\mathrm{fin},1}(H) \simeq^*
\mathcal{P}_{\mathrm{fin},1}(K) \iff H \simeq^* K$. -/
def ReducedPowerMonoidIsoProblem (C : Set (Σ H : Type, Monoid H)) : Prop :=
  ∀ (H K : Type) [Monoid H] [Monoid K], ⟨H, ‹_›⟩ ∈ C → ⟨K, ‹_›⟩ ∈ C →
    Nonempty (ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) ↔ Nonempty (H ≃* K)

/-! ### Conjecture 5.1, Elasticity, and Reduction to $\mathbb{N}$ -/

/-- **Conjecture 5.1 (`sec_05.tex:12-14, 27-31`)**: If $H$ is not a torsion monoid, then every
non-empty finite subset of $\mathbb{N}_{\ge 2}$ belongs to
$\mathscr{L}(\mathcal{P}_{\mathrm{fin},1}(H))$. -/
def Conjecture5_1 (H : Type*) [Monoid H] : Prop :=
  ¬IsTorsionMonoid H → ∀ L : Set ℕ, L.Nonempty → L.Finite → L ⊆ Set.Ici 2 →
    L ∈ systemOfLengths (ReducedFinPowerMonoid H)

/-- Special case of Conjecture 5.1 for $H = (\mathbb{N}, +)$ (`Multiplicative ℕ`). -/
def Conjecture5_1_Nat : Prop :=
  ∀ L : Set ℕ, L.Nonempty → L.Finite → L ⊆ Set.Ici 2 →
    L ∈ systemOfLengths (ReducedFinPowerMonoid (Multiplicative ℕ))

/-- A monoid $M$ is *fully elastic* if every rational $q \ge 1$ is realized as $\max L / \min L$
for some length set $L \in \mathscr{L}(M)$. -/
def IsFullyElasticMonoid (M : Type*) [Monoid M] : Prop :=
  ∀ q : ℚ, 1 ≤ q → ∃ L ∈ systemOfLengths M, ∃ a b : ℕ,
    a ∈ L ∧ b ∈ L ∧ (∀ x ∈ L, a ≤ x ∧ x ≤ b) ∧ 0 < a ∧ (b : ℚ) = q * (a : ℚ)

/-- **Reinhart's Theorem (2026, `sec_05.tex:38-41`)**: $\mathcal{P}_{\mathrm{fin},0}(\mathbb{N})$
is fully elastic. -/
def ReinhartFullElasticity : Prop := IsFullyElasticMonoid (ReducedFinPowerMonoid (Multiplicative ℕ))

/-- Every non-torsion monoid $H$ admits an injective monoid homomorphism
$\varphi : \mathrm{Multiplicative}\ \mathbb{N} \to^* H$. -/
theorem exists_monoidHom_multiplicativeNat_injective_of_not_isTorsionMonoid
    {H : Type*} [Monoid H] (h : ¬IsTorsionMonoid H) :
    ∃ φ : Multiplicative ℕ →* H, Function.Injective φ := by
  obtain ⟨x, hx⟩ : ∃ x : H, ¬(Set.range (fun k : ℕ ↦ x ^ k)).Finite := by
    by_contra! hall; exact h ⟨hall⟩
  let φ : Multiplicative ℕ →* H :=
    { toFun := fun n ↦ x ^ Multiplicative.toAdd n, map_one' := pow_zero x,
      map_mul' := fun a b ↦ pow_add x (Multiplicative.toAdd a) (Multiplicative.toAdd b) }
  refine ⟨φ, fun a b hab ↦ ?_⟩
  by_contra hne
  have hne' : Multiplicative.toAdd a ≠ Multiplicative.toAdd b :=
    fun h ↦ hne (Multiplicative.toAdd.injective h)
  suffices hfin : ∀ m n : ℕ, m < n → x ^ m = x ^ n → (Set.range (fun k : ℕ ↦ x ^ k)).Finite by
    rcases lt_trichotomy (Multiplicative.toAdd a) (Multiplicative.toAdd b) with hlt | heq | hgt
    exacts [hx (hfin _ _ hlt hab), hne' heq, hx (hfin _ _ hgt hab.symm)]
  intro m n hmn hpow
  have hred : ∀ k : ℕ, ∃ i < n, x ^ k = x ^ i := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
      by_cases hkn : k < n; · exact ⟨k, hkn, rfl⟩
      obtain ⟨i, hin, hi⟩ := ih (k - (n - m)) (by omega)
      refine ⟨i, hin, ?_⟩
      rw [← Nat.sub_add_cancel (by omega : n ≤ k), pow_add, ← hpow, ← pow_add,
        show k - n + m = k - (n - m) by omega]; exact hi
  refine ((Set.finite_Iio n).image (fun i ↦ x ^ i)).subset ?_
  rintro _ ⟨k, rfl⟩; obtain ⟨i, hin, hi⟩ := hred k; exact ⟨i, hin, hi.symm⟩

private def mapFreeWord {M₁ M₂ : Type*} [Mul M₁] [Mul M₂] (e : M₁ ≃* M₂) (w : FreeSemigroup M₁) :
    FreeSemigroup M₂ := ⟨e w.head, w.tail.map e⟩
private lemma mapFreeWord_symm_right {M₁ M₂ : Type*} [Mul M₁] [Mul M₂] (e : M₁ ≃* M₂)
    (w : FreeSemigroup M₂) : mapFreeWord e (mapFreeWord e.symm w) = w := by
  cases w; simp [mapFreeWord]
private lemma mapFreeWord_symm_left {M₁ M₂ : Type*} [Mul M₁] [Mul M₂] (e : M₁ ≃* M₂)
    (w : FreeSemigroup M₁) : mapFreeWord e.symm (mapFreeWord e w) = w := by
  cases w; simp [mapFreeWord]
private lemma wordLength_mapFreeWord {M₁ M₂ : Type*} [Mul M₁] [Mul M₂] (e : M₁ ≃* M₂)
    (w : FreeSemigroup M₁) : wordLength (mapFreeWord e w) = wordLength w := by
  rw [wordLength_def, wordLength_def, mapFreeWord, List.length_map]
private lemma mulEquiv_twoSidedDvd_iff {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂)
    {x y : M₁} : TwoSidedDvd M₂ (e x) (e y) ↔ TwoSidedDvd M₁ x y :=
  ⟨fun ⟨u, v, huv⟩ ↦ ⟨e.symm u, e.symm v, by have h := congrArg e.symm huv; simpa using h⟩,
   fun ⟨u, v, huv⟩ ↦ ⟨e u, e v, by rw [huv, map_mul, map_mul]⟩⟩
private lemma mulEquiv_isUnitDivisor_iff {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂)
    (z : M₁) : IsUnitDivisor M₂ (e z) ↔ IsUnitDivisor M₁ z := by
  rw [isUnitDivisor_iff, isUnitDivisor_iff, ← map_one e, mulEquiv_twoSidedDvd_iff]
private lemma mulEquiv_mem_factorizations_mp {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂)
    (x : M₁) (w : FreeSemigroup M₁) (hw : w ∈ factorizations M₁ x) :
    mapFreeWord e w ∈ factorizations M₂ (e x) := by
  have heval : wordEval (mapFreeWord e w) = e (wordEval w) := by
    rw [wordEval_eq_prod_wordLetters, wordEval_eq_prod_wordLetters]
    change ((wordLetters w).map e).prod = e (wordLetters w).prod
    induction wordLetters w with | nil => simp | cons a t ih => simp [ih]
  refine ⟨fun hu ↦ hw.1 ((mulEquiv_isUnitDivisor_iff e x).mp hu), fun b hmem ↦ ?_,
    heval.trans (congrArg e hw.2.2)⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (show b ∈ (wordLetters w).map e from hmem)
  obtain ⟨ha1, ha2⟩ := hw.2.1 a ha
  refine ⟨fun hu ↦ ha1 ((mulEquiv_isUnitDivisor_iff e a).mp hu), fun u v hu hv huv hvua hprod ↦ ?_⟩
  have h1 := mulEquiv_isUnitDivisor_iff e; have h2 := @mulEquiv_twoSidedDvd_iff _ _ _ _ e
  exact ha2 (e.symm u) (e.symm v) (fun h ↦ hu (by simpa using (h1 (e.symm u)).mpr h))
    (fun h ↦ hv (by simpa using (h1 (e.symm v)).mpr h))
    ⟨h2.mp (by simpa using huv.1), fun hd ↦ huv.2 (by simpa using h2.mpr hd)⟩
    ⟨h2.mp (by simpa using hvua.1), fun hd ↦ hvua.2 (by simpa using h2.mpr hd)⟩
    (by rw [← map_mul, ← hprod, e.symm_apply_apply])
private lemma mulEquiv_strictSubFactorization_mp {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (u v : FreeSemigroup M₁) (hs : StrictSubFactorization M₁ u v) :
    StrictSubFactorization M₂ (mapFreeWord e u) (mapFreeWord e v) := by
  obtain ⟨hlt, τ, hτ⟩ := hs
  have h1 := wordLength_mapFreeWord e u; have h2 := wordLength_mapFreeWord e v
  let emb {m n : ℕ} (h : m = n) : Fin m ↪ Fin n :=
    ⟨fun i ↦ ⟨i.1, h ▸ i.2⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  refine ⟨by omega, (emb h1).trans (τ.trans (emb h2.symm)), fun i ↦ ?_⟩
  have ha := hτ ⟨i.1, h1 ▸ i.2⟩; let j := (τ ⟨i.1, h1 ▸ i.2⟩).1
  have hiu : i.1 < (wordLetters u).length := (wordLength_eq_length_wordLetters u) ▸ (h1 ▸ i.2)
  have hiv : j < (wordLetters v).length :=
    (wordLength_eq_length_wordLetters v) ▸ (τ ⟨i.1, h1 ▸ i.2⟩).2
  have hivMap : j < (wordLetters (mapFreeWord e v)).length :=
    (wordLength_eq_length_wordLetters _) ▸ (h2.symm ▸ (τ ⟨i.1, h1 ▸ i.2⟩).2)
  have hl1 : (wordLetters (mapFreeWord e u))[i.1] = e ((wordLetters u)[i.1]'hiu) :=
    List.getElem_map (f := e) (l := wordLetters u)
  have hl2 : (wordLetters (mapFreeWord e v))[j]'hivMap = e ((wordLetters v)[j]'hiv) :=
    List.getElem_map (f := e) (l := wordLetters v)
  change TwoSidedAssoc M₂ (wordLetters (mapFreeWord e u))[i.1]
    ((wordLetters (mapFreeWord e v))[j]'hivMap)
  rw [hl1, hl2]
  exact ⟨(mulEquiv_twoSidedDvd_iff e).mpr ha.1, (mulEquiv_twoSidedDvd_iff e).mpr ha.2⟩
private lemma mulEquiv_systems_subset {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) :
    systemOfLengths M₁ ⊆ systemOfLengths M₂ ∧
      systemOfMinimalLengths M₁ ⊆ systemOfMinimalLengths M₂ := by
  have hmin : ∀ x w, w ∈ minimalFactorizations M₁ x →
      mapFreeWord e w ∈ minimalFactorizations M₂ (e x) := fun x w ⟨hw, hm⟩ ↦
    ⟨mulEquiv_mem_factorizations_mp e x w hw, fun w' hw' hs ↦ hm _
      (by simpa using mulEquiv_mem_factorizations_mp e.symm (e x) w' hw')
      (by simpa only [mapFreeWord_symm_left] using
        mulEquiv_strictSubFactorization_mp e.symm w' (mapFreeWord e w) hs)⟩
  have hset : ∀ x : M₁, lengthSet M₁ x = lengthSet M₂ (e x) ∧
      minimalLengthSet M₁ x = minimalLengthSet M₂ (e x) := fun x ↦ by
    classical
    by_cases hx : x = 1; · subst hx; simp
    have hex : e x ≠ 1 := fun h ↦ hx (e.injective (h.trans (map_one e).symm))
    simp only [lengthSet_def, minimalLengthSet_def, hx, hex, ↓reduceIte]
    refine ⟨Set.ext fun n ↦ ?_, Set.ext fun n ↦ ?_⟩ <;> simp only [Set.mem_image] <;>
      refine ⟨fun ⟨w, hw, hn⟩ ↦ ⟨mapFreeWord e w, ?_, (wordLength_mapFreeWord e w).trans hn⟩,
        fun ⟨w', hw', hn⟩ ↦ ⟨mapFreeWord e.symm w', ?_,
          by rw [← wordLength_mapFreeWord e, mapFreeWord_symm_right]; exact hn⟩⟩
    exacts [mulEquiv_mem_factorizations_mp e x w hw,
      by simpa using mulEquiv_mem_factorizations_mp e.symm (e x) w' hw', hmin x w hw,
      ⟨by simpa using mulEquiv_mem_factorizations_mp e.symm (e x) w' hw'.1, fun u hu hs ↦
        hw'.2 _ (mulEquiv_mem_factorizations_mp e x u hu)
          ((mapFreeWord_symm_right e w').symm ▸
            mulEquiv_strictSubFactorization_mp e u (mapFreeWord e.symm w') hs)⟩]
  refine ⟨?_, ?_⟩ <;> rintro L ⟨⟨x, rfl⟩, hne⟩
  exacts [⟨⟨e x, (hset x).1⟩, hne⟩, ⟨⟨e x, (hset x).2⟩, hne⟩]

/-- **Question 5.2, first observation (`sec_05.tex:74-76`)**: An injective monoid homomorphism
$\varphi : H \to^* K$ induces inclusions $\mathscr{L}(\mathcal{P}_{\mathrm{fin},1}(H)) \subseteq
\mathscr{L}(\mathcal{P}_{\mathrm{fin},1}(K))$ and
$\mathscr{L}^{\mathsf{m}}(\mathcal{P}_{\mathrm{fin},1}(H)) \subseteq
\mathscr{L}^{\mathsf{m}}(\mathcal{P}_{\mathrm{fin},1}(K))$. -/
theorem systemOfLengths_subset_reducedFinPowerMonoid_of_injective
    {H K : Type*} [Monoid H] [Monoid K] (φ : H →* K) (hφ : Function.Injective φ) :
    systemOfLengths (ReducedFinPowerMonoid H) ⊆ systemOfLengths (ReducedFinPowerMonoid K) ∧
      systemOfMinimalLengths (ReducedFinPowerMonoid H) ⊆
        systemOfMinimalLengths (ReducedFinPowerMonoid K) := by
  let imSub : Submonoid K :=
    { carrier := Set.range φ, one_mem' := ⟨1, map_one φ⟩,
      mul_mem' := (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul φ a b⟩) }
  let eHK : H ≃* imSub :=
    { toFun := fun a ↦ ⟨φ a, ⟨a, rfl⟩⟩, invFun := fun y ↦ Classical.choose y.2,
      left_inv := fun a ↦ hφ (Classical.choose_spec (⟨a, rfl⟩ : φ a ∈ Set.range φ)),
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2),
      map_mul' := fun a b ↦ Subtype.ext (map_mul φ a b) }
  have hclosed := reducedFinPowerMonoidSubmonoid_isDivisorClosed imSub
  have heq := mulEquiv_systems_subset
    ((ReducedFinPowerMonoid.congr eHK).trans (reducedFinPowerMonoidSubmonoidEquiv imSub))
  exact ⟨heq.1.trans hclosed.systemOfLengths_subset,
    heq.2.trans hclosed.systemOfMinimalLengths_subset⟩

/-- **Reduction to $(\mathbb{N}, +)$ (`sec_05.tex:18-23`)**: If $H$ is not a torsion monoid, then
$\mathscr{L}(\mathcal{P}_{\mathrm{fin},0}(\mathbb{N})) \subseteq
\mathscr{L}(\mathcal{P}_{\mathrm{fin},1}(H))$. -/
theorem systemOfLengths_reducedFinPowerMonoid_nat_subset_of_not_isTorsionMonoid
    {H : Type*} [Monoid H] (h : ¬IsTorsionMonoid H) :
    systemOfLengths (ReducedFinPowerMonoid (Multiplicative ℕ)) ⊆
      systemOfLengths (ReducedFinPowerMonoid H) := by
  obtain ⟨φ, hφ⟩ := exists_monoidHom_multiplicativeNat_injective_of_not_isTorsionMonoid h
  exact (systemOfLengths_subset_reducedFinPowerMonoid_of_injective φ hφ).1

private lemma left_subset_mul_rfpm {H : Type*} [Monoid H] (X Y : ReducedFinPowerMonoid H) :
    (X : Set H) ⊆ (X * Y : ReducedFinPowerMonoid H) :=
  reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨1, Y, by simp⟩
private lemma right_subset_mul_rfpm {H : Type*} [Monoid H] (X Y : ReducedFinPowerMonoid H) :
    (Y : Set H) ⊆ (X * Y : ReducedFinPowerMonoid H) :=
  reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨X, 1, by simp⟩
private abbrev NatPowerMonoid := ReducedFinPowerMonoid (Multiplicative ℕ)
private lemma exists_max_toAdd {X : NatPowerMonoid} (hX : X ≠ 1) :
    ∃ m : ℕ, 0 < m ∧ Multiplicative.ofAdd m ∈ X ∧ ∀ x ∈ X, Multiplicative.toAdd x ≤ m := by
  obtain ⟨x₀, hx₀X, hx₀1⟩ : ∃ x ∈ X, x ≠ 1 := by
    by_contra! hall; exact hX (ReducedFinPowerMonoid.ext fun z ↦
      ⟨fun hz ↦ hall z hz, fun hz ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hz) ▸ X.one_mem⟩)
  let F := X.coe_finite.toFinset
  obtain ⟨xMax, hxMaxF, hmax⟩ := Finset.exists_mem_eq_sup F
    ⟨1, X.coe_finite.mem_toFinset.mpr X.one_mem⟩ Multiplicative.toAdd
  refine ⟨F.sup Multiplicative.toAdd, ?_, by simpa [hmax] using X.coe_finite.mem_toFinset.mp hxMaxF,
    fun x hx ↦ Finset.le_sup (X.coe_finite.mem_toFinset.mpr hx)⟩
  have h1 : 1 ≤ Multiplicative.toAdd x₀ :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hx₀1 (Multiplicative.toAdd.injective h0)
  have hle : Multiplicative.toAdd x₀ ≤ F.sup Multiplicative.toAdd :=
    Finset.le_sup (X.coe_finite.mem_toFinset.mpr hx₀X)
  omega
private lemma ncard_mul_ge_succ_of_ne_one_nat {A Y : NatPowerMonoid} (hA : A ≠ 1) :
    (Y : Set (Multiplicative ℕ)).ncard + 1 ≤
      ((A * Y : NatPowerMonoid) : Set (Multiplicative ℕ)).ncard := by
  obtain ⟨mA, hmA0, hmA, _⟩ := exists_max_toAdd hA
  obtain ⟨yMax, hyMaxF, hmax⟩ := Finset.exists_mem_eq_sup Y.coe_finite.toFinset
    ⟨1, Y.coe_finite.mem_toFinset.mpr Y.one_mem⟩ Multiplicative.toAdd
  have hnotmem : Multiplicative.ofAdd mA * yMax ∉ (Y : Set (Multiplicative ℕ)) := fun hmemY ↦ by
    have hle := Finset.le_sup (f := Multiplicative.toAdd) (Y.coe_finite.mem_toFinset.mpr hmemY)
    rw [toAdd_mul, toAdd_ofAdd, hmax] at hle; omega
  exact (Set.ncard_insert_of_notMem hnotmem Y.coe_finite) ▸ Set.ncard_le_ncard
    (Set.insert_subset (ReducedFinPowerMonoid.mem_mul.mpr
      ⟨_, hmA, yMax, Y.coe_finite.mem_toFinset.mp hyMaxF, rfl⟩) (right_subset_mul_rfpm A Y))
    (A * Y).coe_finite

/-- Every length set of $\mathcal{P}_{\mathrm{fin},0}(\mathbb{N})$ is finite
(`sec_05.tex:27-31`). -/
theorem finite_lengthSet_reducedFinPowerMonoid_nat
    (X : ReducedFinPowerMonoid (Multiplicative ℕ)) :
    (lengthSet (ReducedFinPowerMonoid (Multiplicative ℕ)) X).Finite := by
  classical
  by_cases hX : X = 1; · subst hX; simp
  simp only [lengthSet_def, hX, ↓reduceIte]
  refine (Set.finite_Iic ((X : Set (Multiplicative ℕ)).ncard - 1)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  have hlist : ∀ l : List NatPowerMonoid,
      (∀ A ∈ l, A ≠ 1) → l.length + 1 ≤ (l.prod : Set (Multiplicative ℕ)).ncard := fun l hl ↦ by
    induction l with | nil => simp | cons A t ih =>
      rw [List.length_cons, List.prod_cons]
      have := ncard_mul_ge_succ_of_ne_one_nat (Y := t.prod) (hl A (List.mem_cons_self ..))
      have := ih fun B hB ↦ hl B (List.mem_cons_of_mem _ hB); omega
  have hcard := hlist (wordLetters w) fun A hA h1 ↦
    (hw.2.1 A hA).1 (h1 ▸ isUnitDivisor_of_isUnit isUnit_one)
  rw [← wordEval_eq_prod_wordLetters, hw.2.2, ← wordLength_eq_length_wordLetters] at hcard
  change wordLength w ≤ (X : Set (Multiplicative ℕ)).ncard - 1; omega

/-- **Equivalence with the $(\mathbb{N}, +)$ case (`sec_05.tex:16-31`)**: Conjecture 5.1 for
$(\mathbb{N}, +)$ implies Conjecture 5.1 for every monoid $H$. -/
theorem conjecture5_1_of_conjecture5_1_nat (H : Type*) [Monoid H]
    (hNat : Conjecture5_1_Nat) : Conjecture5_1 H := fun h L hLne hLfin hLsub ↦
  systemOfLengths_reducedFinPowerMonoid_nat_subset_of_not_isTorsionMonoid h
    (hNat L hLne hLfin hLsub)

/-! ### Question 5.2 (Characterization Problem) and Minimal-Length Bounds -/

/-- **Question 5.2, lengths version (`question:characterization-problem`)**: Characterization
problem for systems of length sets of $\mathcal{P}_{\mathrm{fin},1}(H)$ over a class
$\mathscr{O}$ of finite monoids. -/
def CharacterizationProblemLengths (O : Set (Σ H : Type, Monoid H)) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∀ (H K : Type) [Monoid H] [Monoid K], ⟨H, ‹_›⟩ ∈ O → ⟨K, ‹_›⟩ ∈ O →
    systemOfLengths (ReducedFinPowerMonoid H) = systemOfLengths (ReducedFinPowerMonoid K) →
    (n ≤ Nat.card H ∨ n ≤ Nat.card K) → Nonempty (H ≃* K)

/-- **Question 5.2, minimal lengths version (`question:characterization-problem`)**:
Characterization problem for systems of minimal length sets of $\mathcal{P}_{\mathrm{fin},1}(H)$
over a class $\mathscr{O}$ of finite monoids. -/
def CharacterizationProblemMinimalLengths (O : Set (Σ H : Type, Monoid H)) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∀ (H K : Type) [Monoid H] [Monoid K], ⟨H, ‹_›⟩ ∈ O → ⟨K, ‹_›⟩ ∈ O →
    systemOfMinimalLengths (ReducedFinPowerMonoid H) =
      systemOfMinimalLengths (ReducedFinPowerMonoid K) →
    (n ≤ Nat.card H ∨ n ≤ Nat.card K) → Nonempty (H ≃* K)

/-- **Antoniou–Tringali (2021), Proposition 4.12(i) (`sec_05.tex:77`)**: For every monoid $H$ and
$X \in \mathcal{P}_{\mathrm{fin},1}(H)$, every minimal length $m \in
\mathsf{L}^{\mathsf{m}}_{\mathcal{P}_{\mathrm{fin},1}(H)}(X)$ satisfies $m \le |X| - 1$. -/
theorem minimalLength_le_ncard_sub_one {H : Type*} [Monoid H]
    {X : ReducedFinPowerMonoid H} {m : ℕ}
    (hm : m ∈ minimalLengthSet (ReducedFinPowerMonoid H) X) : m ≤ (X : Set H).ncard - 1 := by
  classical
  by_cases hX : X = 1
  · subst hX; simp only [minimalLengthSet_one, Set.mem_singleton_iff] at hm; omega
  simp only [minimalLengthSet_def, hX, ↓reduceIte] at hm; obtain ⟨w, hw, rfl⟩ := hm
  set L := wordLetters w
  have hLlen : L.length = wordLength w := (wordLength_eq_length_wordLetters w).symm
  have hLprod : L.prod = X := (wordEval_eq_prod_wordLetters w).symm.trans hw.1.2.2
  let P : ℕ → ReducedFinPowerMonoid H := fun k ↦ (L.take k).prod
  have hPm : P (wordLength w) = X := by simp only [P, ← hLlen, List.take_length, hLprod]
  have hPstep : ∀ (i : ℕ) (hi : i < wordLength w),
      P (i + 1) = P i * L[i]'(by rw [hLlen]; exact hi) := fun i hi ↦ by
    simp only [P, List.take_add_one,
      List.getElem?_eq_getElem (by rw [hLlen]; exact hi : i < L.length),
      Option.toList_some, List.prod_append, List.prod_singleton]
  have hPne : ∀ i < wordLength w, P i ≠ P (i + 1) := fun i hi heq ↦ by
    have hm2 : 2 ≤ wordLength w := by
      by_contra hlt; have hm1 : wordLength w = 1 := by have := wordLength_pos w; omega
      have hi0 : i = 0 := by omega
      subst hi0; simp only [zero_add] at heq; rw [← hm1, hPm] at heq; exact hX heq.symm
    let L' := L.eraseIdx i; have hilen : i < L.length := by rw [hLlen]; exact hi
    have hL'_len : L'.length = wordLength w - 1 := by rw [List.length_eraseIdx]; split_ifs; omega
    have hL'_ne : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hL'_prod : L'.prod = X := by
      rw [← hLprod, ← List.take_append_drop i L, List.drop_eq_getElem_cons hilen,
        List.prod_append, List.prod_cons, ← mul_assoc]
      change _ = P i * L[i]'hilen * _; rw [← hPstep i hi, ← heq]
      dsimp only [L']; rw [List.eraseIdx_eq_take_drop_succ, List.prod_append]
    let w' := wordOfList L' hL'_ne
    have hw'_len : wordLength w' = wordLength w - 1 := by
      rw [wordLength_eq_length_wordLetters, wordLetters_wordOfList, hL'_len]
    let τ : Fin (wordLength w') ↪ Fin (wordLength w) :=
      ⟨fun j ↦ if j.1 < i then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩, fun j₁ j₂ hjj ↦ by
        dsimp only at hjj; split_ifs at hjj <;> simp only [Fin.mk.injEq] at hjj <;>
          exact Fin.ext (by omega)⟩
    refine hw.2 w' ⟨hw.1.1, fun a ha ↦
        hw.1.2.1 a (List.mem_of_mem_eraseIdx (wordLetters_wordOfList L' hL'_ne ▸ ha)),
        (wordEval_wordOfList L' hL'_ne).trans hL'_prod⟩ ⟨by omega, τ, fun j ↦ ?_⟩
    have hget : (wordLetters w')[j.1] = L[(τ j).1] := by
      rw [List.getElem_of_eq (wordLetters_wordOfList L' hL'_ne) _, List.getElem_eraseIdx]
      split_ifs with hlt <;> congr 1
      · change j.1 = (if j.1 < i then (⟨j.1, by omega⟩ : Fin _) else ⟨j.1 + 1, by omega⟩).1
        simp only [hlt, ↓reduceIte]
      · change j.1 + 1 = (if j.1 < i then (⟨j.1, by omega⟩ : Fin _) else ⟨j.1 + 1, by omega⟩).1
        simp only [hlt, ↓reduceIte]
    rw [hget]; exact twoSidedAssoc_refl _
  have hcard_le : ∀ k ≤ wordLength w, 1 + k ≤ (P k : Set H).ncard := fun k hk ↦ by
    induction k with
    | zero => change 1 + 0 ≤ ((1 : ReducedFinPowerMonoid H) : Set H).ncard; simp
    | succ k ih =>
      have := ih (by omega); have hsubk : (P k : Set H) ⊆ (P (k + 1) : Set H) :=
        (hPstep k (by omega)) ▸ left_subset_mul_rfpm _ _
      have := Set.ncard_lt_ncard (ssubset_of_subset_of_ne hsubk fun h ↦
        hPne k (by omega) (SetLike.coe_injective h)) (P (k + 1)).coe_finite; omega
  have hfinal := hcard_le (wordLength w) le_rfl; rw [hPm] at hfinal; omega

/-- **Corollary (`sec_05.tex:77`)**: When $H$ is finite, the system of minimal length sets of
$\mathcal{P}_{\mathrm{fin},1}(H)$ is contained in the power set of $\llb 0, |H| - 1 \rrb$. -/
theorem systemOfMinimalLengths_subset_powerset_Icc_card_sub_one (H : Type*) [Monoid H] [Finite H] :
    systemOfMinimalLengths (ReducedFinPowerMonoid H) ⊆
      Set.powerset (Finset.Icc 0 (Nat.card H - 1) : Set ℕ) := by
  rintro L ⟨⟨X, rfl⟩, _⟩ m hm
  have := minimalLength_le_ncard_sub_one hm
  have := Set.ncard_univ H ▸ Set.ncard_le_ncard (Set.subset_univ (X : Set H))
  simp only [Finset.coe_Icc, Set.mem_Icc, zero_le, true_and]; omega

/-! ### Question 5.3 and Realization of $\mathbb{N}_{\ge 2}$ in Unions of Length Sets -/

/-- The union $\mathscr{U}_k(M) = \bigcup_{k \in L \in \mathscr{L}(M)} L$ of all length sets
of $M$ containing $k$. -/
def unionOfLengthSets (M : Type*) [Monoid M] (k : ℕ) : Set ℕ :=
  ⋃ L ∈ {L ∈ systemOfLengths M | k ∈ L}, L

/-- The union $\mathscr{U}_k^{\mathsf{m}}(M) = \bigcup_{k \in L \in \mathscr{L}^{\mathsf{m}}(M)} L$
of all minimal length sets of $M$ containing $k$. -/
def unionOfMinimalLengthSets (M : Type*) [Monoid M] (k : ℕ) : Set ℕ :=
  ⋃ L ∈ {L ∈ systemOfMinimalLengths M | k ∈ L}, L

/-- Predicate asserting that a set of natural numbers is an interval (order-convex). -/
def IsNatInterval (S : Set ℕ) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ c : ℕ, a ≤ c → c ≤ b → c ∈ S

private def natAtom : NatPowerMonoid := ReducedFinPowerMonoid.pair (Multiplicative.ofAdd 1)
private instance instIsAcyclicMonoidNatPowerMonoid : IsAcyclicMonoid NatPowerMonoid := by
  have htf : IsTorsionFreeMonoid (Multiplicative ℤ) := ⟨fun x hfin ↦ by
    by_contra hx1
    have h0 : Multiplicative.toAdd x ≠ 0 := fun h ↦ hx1 (Multiplicative.toAdd.injective h)
    refine Set.infinite_range_of_injective (fun m n hmn ↦ ?_) hfin
    have h := congrArg Multiplicative.toAdd hmn; simp only [toAdd_pow, nsmul_eq_mul] at h
    exact Nat.cast_injective (mul_right_cancel₀ h0 h)⟩
  exact reducedFinPowerMonoid_isAcyclicMonoid_of_submonoid_torsionFreeGroup (Multiplicative ℤ)
    { toFun := fun n ↦ Multiplicative.ofAdd ((Multiplicative.toAdd n : ℕ) : ℤ),
      map_one' := rfl, map_mul' := fun a b ↦ by simp }
    fun _ _ h ↦ Multiplicative.toAdd.injective (Int.ofNat.inj (congrArg Multiplicative.toAdd h))
private lemma natAtom_irreducible : Irreducible natAtom :=
  IsAcyclicMonoid.irreducible_of_isPreorderIrreducible (reducedFinPowerMonoid_pair_isQuark
    fun h ↦ by have := congrArg Multiplicative.toAdd h; simp at this).isPreorderIrreducible
private lemma irreducible_of_ne_one_of_not_mul {A : NatPowerMonoid} (hA : A ≠ 1)
    (hmul : ∀ B C : NatPowerMonoid, B ≠ 1 → C ≠ 1 → A ≠ B * C) : Irreducible A := by
  let _ := reducedFinPowerMonoid_subsingleton_units (Multiplicative ℕ)
  refine ⟨fun ⟨u, hu⟩ ↦ hA (hu ▸ congrArg Units.val (Subsingleton.elim u 1)), fun {B C} hBC ↦ ?_⟩
  exact if hB : B = 1 then Or.inl (hB ▸ isUnit_one)
    else if hC : C = 1 then Or.inr (hC ▸ isUnit_one) else False.elim (hmul B C hB hC hBC)
private def oddAtom (j : ℕ) : NatPowerMonoid :=
  ⟨insert 1 ((fun i : ℕ ↦ Multiplicative.ofAdd (2 * i + 1)) '' Set.Iic j),
    ((Set.finite_Iic j).image _).insert 1, Set.mem_insert 1 _⟩
private lemma mem_oddAtom_iff {j : ℕ} {z : Multiplicative ℕ} :
    z ∈ oddAtom j ↔ Multiplicative.toAdd z = 0 ∨ ∃ i ≤ j, Multiplicative.toAdd z = 2 * i + 1 := by
  change z ∈ insert 1 ((fun i : ℕ ↦ Multiplicative.ofAdd (2 * i + 1)) '' Set.Iic j) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_Iic]
  exact ⟨by rintro (rfl | ⟨i, hij, rfl⟩); exacts [Or.inl rfl, Or.inr ⟨i, hij, rfl⟩],
    by rintro (hz | ⟨i, hij, hzi⟩); exacts [Or.inl (Multiplicative.toAdd.injective hz),
      Or.inr ⟨i, hij, Multiplicative.toAdd.injective hzi.symm⟩]⟩
private lemma oddAtom_irreducible {j : ℕ} (hj : 1 ≤ j) : Irreducible (oddAtom j) := by
  refine irreducible_of_ne_one_of_not_mul (fun h1 ↦ ?_) fun B C hB hC hBC ↦ ?_
  · have hmem : Multiplicative.ofAdd 1 ∈ (1 : NatPowerMonoid) :=
      h1 ▸ mem_oddAtom_iff.mpr (Or.inr ⟨0, by omega, rfl⟩)
    rw [ReducedFinPowerMonoid.mem_one_iff] at hmem; simp at hmem
  · obtain ⟨mB, _, hmBB, _⟩ := exists_max_toAdd hB; obtain ⟨mC, _, hmCC, _⟩ := exists_max_toAdd hC
    rcases mem_oddAtom_iff.mp (hBC ▸ left_subset_mul_rfpm B C hmBB) with _ | ⟨_, _, _⟩ <;>
      rcases mem_oddAtom_iff.mp (hBC ▸ right_subset_mul_rfpm B C hmCC) with _ | ⟨_, _, _⟩ <;>
      rcases mem_oddAtom_iff.mp (hBC ▸ ReducedFinPowerMonoid.mem_mul.mpr ⟨_, hmBB, _, hmCC, rfl⟩)
        with _ | ⟨_, _, _⟩ <;> simp at * <;> omega
private def evenTailAtom (m : ℕ) : NatPowerMonoid :=
  ⟨insert (Multiplicative.ofAdd (2 * m + 2)) (oddAtom m : Set (Multiplicative ℕ)),
    (oddAtom m).coe_finite.insert _, Set.mem_insert_of_mem _ (oddAtom m).one_mem⟩
private lemma mem_evenTailAtom_iff {m : ℕ} {z : Multiplicative ℕ} :
    z ∈ evenTailAtom m ↔ Multiplicative.toAdd z = 0 ∨
      (∃ i ≤ m, Multiplicative.toAdd z = 2 * i + 1) ∨ Multiplicative.toAdd z = 2 * m + 2 := by
  change z ∈ insert (Multiplicative.ofAdd (2 * m + 2)) (oddAtom m : Set (Multiplicative ℕ)) ↔ _
  rw [Set.mem_insert_iff, SetLike.mem_coe, mem_oddAtom_iff]
  exact ⟨by rintro (rfl | h0 | hodd); exacts [Or.inr (Or.inr rfl), Or.inl h0, Or.inr (Or.inl hodd)],
    by rintro (h0 | hodd | htop); exacts [Or.inr (Or.inl h0), Or.inr (Or.inr hodd),
      Or.inl (Multiplicative.toAdd.injective (by rw [toAdd_ofAdd]; exact htop))]⟩
private lemma mem_natAtom_iff {z : Multiplicative ℕ} :
    z ∈ natAtom ↔ Multiplicative.toAdd z ≤ 1 := by
  rw [natAtom, ReducedFinPowerMonoid.mem_pair_iff]
  exact ⟨by rintro (rfl | rfl) <;> simp, fun h ↦ by
    rcases (by omega : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1) with h0 | h1
    exacts [Or.inl (Multiplicative.toAdd.injective h0), Or.inr (Multiplicative.toAdd.injective h1)]⟩
private lemma evenTailAtom_not_mul_of_mem_one {m : ℕ} (hm : 2 ≤ m)
    {B C : NatPowerMonoid} (h1B : Multiplicative.ofAdd 1 ∈ B)
    (hBmax : ∀ x ∈ B, Multiplicative.toAdd x ≤ 1) : evenTailAtom m ≠ B * C := by
  have hBeq : B = natAtom := ReducedFinPowerMonoid.ext fun z ↦
    ⟨fun hz ↦ mem_natAtom_iff.mpr (hBmax z hz), fun hz ↦ by
      rcases ReducedFinPowerMonoid.mem_pair_iff.mp hz with rfl | rfl; exacts [B.one_mem, h1B]⟩
  intro heq; rw [hBeq] at heq
  obtain ⟨u, hu, c, hc, huc⟩ := ReducedFinPowerMonoid.mem_mul.mp
    (heq ▸ mem_evenTailAtom_iff.mpr (Or.inr (Or.inl ⟨1, by omega, rfl⟩)))
  rcases ReducedFinPowerMonoid.mem_pair_iff.mp hu with rfl | rfl
  · have hc3 : Multiplicative.toAdd c = 3 := by
      have := congrArg Multiplicative.toAdd huc; simp only [toAdd_one, toAdd_mul, zero_add] at this
      exact this
    rcases mem_evenTailAtom_iff.mp (heq ▸ ReducedFinPowerMonoid.mem_mul.mpr
      ⟨Multiplicative.ofAdd 1, ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inr rfl), c, hc,
        Multiplicative.toAdd.injective (by rw [toAdd_mul, hc3])⟩) with
      _ | ⟨_, _, _⟩ | _ <;> simp at * <;> omega
  · have := congrArg Multiplicative.toAdd huc; change 1 + Multiplicative.toAdd c = 3 at this
    rcases mem_evenTailAtom_iff.mp (heq ▸ right_subset_mul_rfpm natAtom C hc) with
      _ | ⟨_, _, _⟩ | _ <;> omega
private lemma evenTailAtom_irreducible {m : ℕ} (hm : 2 ≤ m) : Irreducible (evenTailAtom m) := by
  refine irreducible_of_ne_one_of_not_mul (fun h1 ↦ ?_) fun B C hB hC hBC ↦ ?_
  · have hmem : Multiplicative.ofAdd 1 ∈ (1 : NatPowerMonoid) :=
      h1 ▸ mem_evenTailAtom_iff.mpr (Or.inr (Or.inl ⟨0, by omega, rfl⟩))
    have := congrArg Multiplicative.toAdd (ReducedFinPowerMonoid.mem_one_iff.mp hmem); simp at this
  · obtain ⟨mB, _, hmBB, hBmax⟩ := exists_max_toAdd hB
    obtain ⟨mC, _, hmCC, hCmax⟩ := exists_max_toAdd hC
    have hsum_le : mB + mC ≤ 2 * m + 2 := by
      rcases mem_evenTailAtom_iff.mp
        (hBC ▸ ReducedFinPowerMonoid.mem_mul.mpr ⟨_, hmBB, _, hmCC, rfl⟩)
        with _ | ⟨_, _, _⟩ | _ <;> simp at * <;> omega
    obtain ⟨p, hpm, rfl⟩ : ∃ p ≤ m, mB = 2 * p + 1 := by
      rcases mem_evenTailAtom_iff.mp (hBC ▸ left_subset_mul_rfpm B C hmBB) with
        _ | hodd | _ <;> simp at * <;> omega
    obtain ⟨q, hqm, rfl⟩ : ∃ q ≤ m, mC = 2 * q + 1 := by
      rcases mem_evenTailAtom_iff.mp (hBC ▸ right_subset_mul_rfpm B C hmCC) with
        _ | hodd | _ <;> simp at * <;> omega
    obtain ⟨b, hbB, c, hcC, hbc⟩ := ReducedFinPowerMonoid.mem_mul.mp
      (hBC ▸ mem_evenTailAtom_iff.mpr (Or.inr (Or.inl ⟨0, by omega, rfl⟩)))
    have hbc1 : Multiplicative.toAdd b + Multiplicative.toAdd c = 1 := by
      have h := congrArg Multiplicative.toAdd hbc; simp only [toAdd_mul] at h; exact h
    have hcontra : ∀ {X Y : NatPowerMonoid} {r s : ℕ}, r ≤ m → s ≤ m → r + s ≤ m →
        evenTailAtom m = X * Y → (∀ x ∈ X, Multiplicative.toAdd x ≤ 2 * r + 1) →
        Multiplicative.ofAdd (2 * s + 1) ∈ Y → Multiplicative.ofAdd 1 ∈ X → False := by
      intro X Y r s hr hs hrs hXY hXmax hsY h1X
      have hsm : s = m := by
        rcases mem_evenTailAtom_iff.mp
          (hXY ▸ ReducedFinPowerMonoid.mem_mul.mpr ⟨_, h1X, _, hsY, rfl⟩)
          with _ | ⟨_, _, _⟩ | _ <;> simp at * <;> omega
      have hr0 : r = 0 := by omega
      exact evenTailAtom_not_mul_of_mem_one hm h1X (fun x hx ↦ by have := hXmax x hx; omega) hXY
    rcases (by omega : Multiplicative.toAdd b = 1 ∨ Multiplicative.toAdd c = 1) with hb1 | hc1
    · exact hcontra hpm hqm (by omega) hBC hBmax hmCC (Multiplicative.toAdd.injective hb1 ▸ hbB)
    · exact hcontra hqm hpm (by omega) (hBC.trans (mul_comm B C)) hCmax hmBB
        (Multiplicative.toAdd.injective hc1 ▸ hcC)
private lemma mem_natAtom_pow_iff {n : ℕ} {z : Multiplicative ℕ} :
    z ∈ natAtom ^ n ↔ Multiplicative.toAdd z ≤ n := by
  induction n generalizing z with
  | zero => rw [pow_zero, ReducedFinPowerMonoid.mem_one_iff]; exact
      ⟨fun h ↦ by simp [h], fun h ↦ Multiplicative.toAdd.injective (by simp at h ⊢; omega)⟩
  | succ n ih =>
    rw [pow_succ, ReducedFinPowerMonoid.mem_mul]; refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have := ih.mp hx; have := mem_natAtom_iff.mp hy
      have := congrArg Multiplicative.toAdd hxy; rw [toAdd_mul] at this; omega
    · exact if hzn : Multiplicative.toAdd z ≤ n then ⟨z, ih.mpr hzn, 1, natAtom.one_mem, mul_one z⟩
      else ⟨Multiplicative.ofAdd n, ih.mpr (by simp), Multiplicative.ofAdd 1,
        mem_natAtom_iff.mpr (by simp), Multiplicative.toAdd.injective (by simp; omega)⟩
private lemma natAtom_mul_eq_pow {r : ℕ} (hr : 1 ≤ r) {B : NatPowerMonoid}
    (hmax : ∀ y ∈ B, Multiplicative.toAdd y ≤ r - 1)
    (hdec : ∀ n ≤ r, ∃ a ≤ 1, ∃ y ∈ B, Multiplicative.ofAdd a * y = Multiplicative.ofAdd n) :
    natAtom * B = natAtom ^ r := by
  ext z; refine ⟨fun h ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := ReducedFinPowerMonoid.mem_mul.mp h
    have := mem_natAtom_iff.mp hx; have := hmax y hy
    have h' := congrArg Multiplicative.toAdd hxy; rw [toAdd_mul] at h'
    exact mem_natAtom_pow_iff.mpr (by omega)
  · obtain ⟨a, ha, y, hy, hxy⟩ := hdec (Multiplicative.toAdd z) (mem_natAtom_pow_iff.mp hz)
    exact ReducedFinPowerMonoid.mem_mul.mpr
      ⟨_, mem_natAtom_iff.mpr (by simpa), y, hy, hxy.trans (ofAdd_toAdd z)⟩
private lemma natAtom_mul_pair_two :
    natAtom * ReducedFinPowerMonoid.pair (Multiplicative.ofAdd 2) = natAtom ^ 3 :=
  natAtom_mul_eq_pow (by omega)
    (fun y hy ↦ by rcases ReducedFinPowerMonoid.mem_pair_iff.mp hy with rfl | rfl <;> simp)
    fun n hn ↦ if hn2 : n < 2 then
      ⟨n, by omega, 1, ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inl rfl), mul_one _⟩
    else ⟨n - 2, by omega, Multiplicative.ofAdd 2,
      ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inr rfl), by rw [← ofAdd_add]; congr 1; omega⟩
private lemma natAtom_mul_oddAtom (j : ℕ) : natAtom * oddAtom j = natAtom ^ (2 * j + 2) :=
  natAtom_mul_eq_pow (by omega)
    (fun y hy ↦ by rcases mem_oddAtom_iff.mp hy with _ | ⟨_, _, _⟩ <;> omega)
    fun n hn ↦ if hn0 : n = 0 then ⟨0, by omega, 1, (oddAtom j).one_mem, by simp [hn0]⟩
    else ⟨(n - 1) % 2, by omega, Multiplicative.ofAdd (2 * ((n - 1) / 2) + 1),
      mem_oddAtom_iff.mpr (Or.inr ⟨(n - 1) / 2, by omega, by simp⟩),
      by rw [← ofAdd_add]; congr 1; omega⟩
private lemma natAtom_mul_evenTailAtom (m : ℕ) : natAtom * evenTailAtom m = natAtom ^ (2 * m + 3) :=
  natAtom_mul_eq_pow (by omega)
    (fun y hy ↦ by rcases mem_evenTailAtom_iff.mp hy with _ | ⟨_, _, _⟩ | _ <;> omega)
    fun n hn ↦ by
      by_cases htop : n = 2 * m + 3
      · exact ⟨1, by omega, Multiplicative.ofAdd (2 * m + 2),
          mem_evenTailAtom_iff.mpr (Or.inr (Or.inr (by simp))), by rw [← ofAdd_add]; congr 1; omega⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := ReducedFinPowerMonoid.mem_mul.mp
          (show Multiplicative.ofAdd n ∈ natAtom * oddAtom m by
            rw [natAtom_mul_oddAtom, mem_natAtom_pow_iff, toAdd_ofAdd]; omega)
        exact ⟨Multiplicative.toAdd x, mem_natAtom_iff.mp hx, y, Set.mem_insert_of_mem _ hy,
          by simpa using hxy⟩
private lemma mem_lengthSet_of_list {X : NatPowerMonoid} (hX : X ≠ 1) (l : List NatPowerMonoid)
    (hl_ne : l ≠ []) (hl_irr : ∀ A ∈ l, Irreducible A) (hl_prod : l.prod = X) :
    l.length ∈ lengthSet NatPowerMonoid X := by
  classical
  simp only [lengthSet_def, hX, ↓reduceIte]
  refine ⟨wordOfList l hl_ne, ⟨fun ⟨u, v, huv⟩ ↦ hX (ReducedFinPowerMonoid.ext fun z ↦
      ⟨fun hz ↦ reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨u, v, huv⟩ hz,
       fun hz ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hz) ▸ X.one_mem⟩), fun A hA ↦ ?_,
    (wordEval_wordOfList l hl_ne).trans hl_prod⟩,
    by rw [wordLength_eq_length_wordLetters, wordLetters_wordOfList]⟩
  rw [wordLetters_wordOfList] at hA
  exact (isQuark_of_irreducible (hl_irr A hA)).isPreorderIrreducible
private lemma natAtom_pow_ne_one {n : ℕ} (hn : 1 ≤ n) : natAtom ^ n ≠ 1 := fun h1 ↦ by
  have := congrArg Multiplicative.toAdd (ReducedFinPowerMonoid.mem_one_iff.mp
    (h1 ▸ mem_natAtom_pow_iff.mpr (by rw [toAdd_ofAdd]))); simp at this; omega
private lemma atom_pow_add_mem_lengthSet (r n m : ℕ) {B : NatPowerMonoid} (hB : Irreducible B)
    (hprod : natAtom * B = natAtom ^ r) (hr : 1 ≤ r) (hm : m = n + r) :
    n + 2 ∈ lengthSet NatPowerMonoid (natAtom ^ m) := by
  subst hm; rw [← show (List.replicate n natAtom ++ [natAtom, B]).length = n + 2 by simp]
  refine mem_lengthSet_of_list (natAtom_pow_ne_one (by omega)) _ (by simp) (fun A hA ↦ ?_)
    (by rw [List.prod_append, List.prod_replicate, List.prod_cons, List.prod_singleton,
      hprod, ← pow_add])
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with hA | rfl | rfl
  exacts [(List.mem_replicate.mp hA).2 ▸ natAtom_irreducible, natAtom_irreducible, hB]
private lemma natAtom_pow_mem_lengthSet {n : ℕ} (hn : 2 ≤ n) :
    n ∈ lengthSet NatPowerMonoid (natAtom ^ n) :=
  (show n - 2 + 2 = n by omega) ▸
    atom_pow_add_mem_lengthSet 2 (n - 2) n natAtom_irreducible (sq natAtom).symm (by omega)
      (by omega)
private lemma exists_mem_lengthSet_pair_of_le {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) :
    ∃ X : NatPowerMonoid, k ∈ lengthSet NatPowerMonoid X ∧ l ∈ lengthSet NatPowerMonoid X := by
  have hp2 : Irreducible (ReducedFinPowerMonoid.pair (Multiplicative.ofAdd 2)) :=
    IsAcyclicMonoid.irreducible_of_isPreorderIrreducible (reducedFinPowerMonoid_pair_isQuark
      fun h ↦ by have := congrArg Multiplicative.toAdd h; simp at this).isPreorderIrreducible
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  let p := @natAtom_pow_mem_lengthSet; let f := atom_pow_add_mem_lengthSet
  rcases eq_or_ne d 0 with rfl | _
  · exact ⟨natAtom ^ (k' + 2), p (by omega), p (by omega)⟩
  rcases eq_or_ne d 1 with rfl | _
  · exact ⟨natAtom ^ (k' + 3), f 3 k' (k' + 3) hp2 natAtom_mul_pair_two (by omega) (by omega),
      p (by omega)⟩
  rcases eq_or_ne d 3 with rfl | _
  · exact ⟨natAtom ^ (k' + 6), f 6 k' (k' + 6) (oddAtom_irreducible (by omega : 1 ≤ 2))
      (natAtom_mul_oddAtom 2) (by omega) (by omega),
      (show k' + 3 + 2 = k' + 2 + 3 by omega) ▸
        f 3 (k' + 3) (k' + 6) hp2 natAtom_mul_pair_two (by omega) (by omega)⟩
  rcases Nat.even_or_odd d with ⟨j, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨natAtom ^ (k' + 2 + (j + j)), f (2 * j + 2) k' _
      (oddAtom_irreducible (by omega : 1 ≤ j)) (natAtom_mul_oddAtom j) (by omega) (by omega),
      p (by omega)⟩
  · exact ⟨natAtom ^ (k' + 2 + (2 * m + 1)), f (2 * m + 3) k' _
      (evenTailAtom_irreducible (by omega : 2 ≤ m)) (natAtom_mul_evenTailAtom m)
      (by omega) (by omega), p (by omega)⟩

/-- **Fan–Tringali (2018), Proposition 4.8 (`sec_05.tex:114-119`)**: For every $k \ge 2$,
$\llb 2, \infty \rrb \subseteq \mathscr{U}_k(\mathcal{P}_{\mathrm{fin},0}(\mathbb{N}))$. -/
theorem Ici_two_subset_unionOfLengthSets_reducedFinPowerMonoid_nat {k : ℕ} (hk : 2 ≤ k) :
    Set.Ici 2 ⊆ unionOfLengthSets (ReducedFinPowerMonoid (Multiplicative ℕ)) k := fun l hl ↦ by
  obtain ⟨X, hkX, hlX⟩ := (le_total k l).elim (exists_mem_lengthSet_pair_of_le hk)
    fun hlk ↦ let ⟨X, hlX, hkX⟩ := exists_mem_lengthSet_pair_of_le hl hlk; ⟨X, hkX, hlX⟩
  simp only [unionOfLengthSets, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨lengthSet NatPowerMonoid X,
    ⟨⟨⟨X, rfl⟩, fun hemp ↦ by rw [hemp] at hkX; exact hkX⟩, hkX⟩, hlX⟩

/-- **Corollary (`sec_05.tex:114-119`)**: If $H$ is not a torsion monoid, then
$\llb 2, \infty \rrb \subseteq \mathscr{U}_k(\mathcal{P}_{\mathrm{fin},1}(H))$
for every $k \ge 2$. -/
theorem Ici_two_subset_unionOfLengthSets_of_not_isTorsionMonoid
    {H : Type*} [Monoid H] (h : ¬IsTorsionMonoid H) {k : ℕ} (hk : 2 ≤ k) :
    Set.Ici 2 ⊆ unionOfLengthSets (ReducedFinPowerMonoid H) k := fun _ hl ↦
  Set.iUnion₂_mono' (fun L hL ↦ ⟨L,
    ⟨systemOfLengths_reducedFinPowerMonoid_nat_subset_of_not_isTorsionMonoid h hL.1, hL.2⟩,
    Set.Subset.rfl⟩) (Ici_two_subset_unionOfLengthSets_reducedFinPowerMonoid_nat hk hl)

/-! ### Conjecture 5.4 (Unimodality Conjecture) -/

/-- The count $\alpha_{k,l}(H)$ of $k$-element atoms of $\mathcal{P}_{\mathrm{fin},0}(H)$
whose maximum is at most $l$, for a submonoid $H \le (\mathbb{N}, +)$. -/
noncomputable def numAtomsOfCardAndMaxLe (H : Submonoid (Multiplicative ℕ)) (k l : ℕ) : ℕ :=
  ({A : ReducedFinPowerMonoid H | Irreducible A ∧ (A : Set H).ncard = k ∧
    ∀ x ∈ A, Multiplicative.toAdd (x : Multiplicative ℕ) ≤ l}).ncard

/-- **Conjecture 5.4 (`conj:unimodality`, `sec_05.tex:124-127`)**: For each $l \in \mathbb{N}$,
the sequence $(\alpha_{0,l}(H), \dots, \alpha_{l,l}(H))$ is unimodal. -/
def UnimodalityConjecture (H : Submonoid (Multiplicative ℕ)) : Prop := ∀ l : ℕ, ∃ k : ℕ, k ≤ l ∧
  (∀ i j : ℕ, i ≤ j → j ≤ k → numAtomsOfCardAndMaxLe H i l ≤ numAtomsOfCardAndMaxLe H j l) ∧
  (∀ i j : ℕ, k ≤ i → i ≤ j → j ≤ l → numAtomsOfCardAndMaxLe H j l ≤ numAtomsOfCardAndMaxLe H i l)

/-- Special case of Conjecture 5.4 for $H = (\mathbb{N}, +)$ (`⊤`). -/
def UnimodalityConjecture_Nat : Prop := UnimodalityConjecture ⊤

end Papers.arxiv_2602_15754
