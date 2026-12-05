module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushka Tonapi and Dana Paquin,
   "On Coprime-Preserving Transformations and Dynamic Coprime Labeling" ("Dynamic Coprime
   Labeling: A Novel Framework for Time-Sensitive Networks"), arXiv:2603.22552 (v1),
   https://arxiv.org/abs/2603.22552v1. Original paper copyright (c) 2026 Anushka Tonapi and Dana
   Paquin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.Korselt
public import Papers.arxiv_2603_22552.Defs

/-!
# Graph-Carmichael Periods and the 561 Example

This module formalizes the modular vertex-order and graph-period theory for the Carmichael
function and the worked $n = 561 = 3 \cdot 11 \cdot 17$ Carmichael-number example from Anushka
Tonapi and Dana Paquin, *Dynamic Coprime Labeling: A Novel Framework for Time-Sensitive Networks*
(`arXiv:2603.22552v1`, `Tonapi.tex:543–622`):

1. **Carmichael function, modular vertex order, and graph period**:
   - Least-positive-exponent characterization `isLeast_carmichael_modEq` of
     `ArithmeticFunction.carmichael n` via $a^m \equiv 1 \pmod n$ for all $\gcd(a, n) = 1$,
     together with `carmichael_pos` and `carmichael_dvd_iff_forall_coprime_pow_modEq_one`.
   - Modular vertex order `vertexOrderMod`, canonical lift `unitLabelingOfCoprime` of coprime
     `ℕ+` labelings into `(ZMod n)ˣ` with least-order characterization
     `isLeast_vertexOrderMod_unitLabelingOfCoprime`, and graph period `graphPeriodMod`
     ($\lambda_G(n) = \mathrm{lcm}_{v \in V(G)} T_v$).
   - Divisibility `graphPeriodMod_dvd_carmichael`, equality
     `graphPeriodMod_eq_carmichael_of_closure_eq_top` when the vertex labels generate
     $(\mathbb{Z}/n\mathbb{Z})^\times$, lifted `ℕ+` periodicity
     `graphPeriodMod_unitLabelingOfCoprime_eq_carmichael`, and Carmichael-number divisibility
     `graphPeriodMod_eq_carmichael_and_dvd_sub_one_of_isCarmichael`
     ($\lambda_G(n) = \lambda(n) \mid n - 1$).
2. **Worked example $n = 561 = 3 \cdot 11 \cdot 17$ on $C_3$**:
   - Prime-factor unit-group cardinalities (`card_units_zmod_three`, `card_units_zmod_eleven`,
     `card_units_zmod_seventeen`), Chinese Remainder Theorem isomorphisms `zmod561RingEquiv` and
     `unitsZMod561MulEquiv`, arithmetic identities `lcm_two_ten_sixteen` and `eighty_dvd_560`, and
     the Carmichael recall `isCarmichael_561`.
   - Concrete generating coprime labeling `c3Carmichael561Labeling` (`![188, 409, 1057]`) on
     `cycleGraph 3`, proving `closure_range_c3Carmichael561Units`,
     `graphPeriodMod_c3Carmichael561Units` ($\lambda_{C_3}(561) = 80$),
     `graphPeriodMod_c3Carmichael561Units_and_dvd_560` ($\lambda_{C_3}(561) = \lambda(561) \mid
     560$), and period-$80$ congruences modulo $561$ for pure powers and `powerDCLMap k` iterates
     with $\gcd(k, 80) = 1$.
-/

public section

namespace Papers.arxiv_2603_22552

open SimpleGraph

/-! ### 1. Least-Exponent Characterization of the Carmichael Function -/

/-- For every nonzero modulus `n`, `ArithmeticFunction.carmichael n` is strictly positive. -/
theorem carmichael_pos {n : ℕ} [NeZero n] : 0 < ArithmeticFunction.carmichael n :=
  Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient n)
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))

/-- For every nonzero modulus `n`, `ArithmeticFunction.carmichael n` divides `m` if and only if
$a^m \equiv 1 \pmod n$ holds for every natural number `a` coprime to `n`. -/
theorem carmichael_dvd_iff_forall_coprime_pow_modEq_one {n m : ℕ} [NeZero n] :
    ArithmeticFunction.carmichael n ∣ m ↔ ∀ a : ℕ, a.Coprime n → a ^ m ≡ 1 [MOD n] := by
  rw [ArithmeticFunction.carmichael_eq_exponent (NeZero.ne n),
    Monoid.exponent_dvd_iff_forall_pow_eq_one]
  refine ⟨fun hu a ha ↦ ?_, fun hmod u ↦ ?_⟩
  · have hval := congrArg Units.val (hu (ZMod.unitOfCoprime a ha))
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hval
    exact (ZMod.natCast_eq_natCast_iff (a ^ m) 1 n).mp (by simpa [Nat.cast_pow] using hval)
  · have hcop : (u : ZMod n).val.Coprime n := ZMod.val_coe_unit_coprime u
    have hcast : (((u : ZMod n).val ^ m : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff _ 1 n).mpr (hmod _ hcop)
    rw [Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one] at hcast
    exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using hcast)

/-- For every nonzero modulus `n`, `ArithmeticFunction.carmichael n` is the least positive integer
`m` such that $a^m \equiv 1 \pmod n$ for all natural numbers `a` coprime to `n`. -/
theorem isLeast_carmichael_modEq {n : ℕ} [NeZero n] :
    IsLeast {m : ℕ | 0 < m ∧ ∀ a : ℕ, a.Coprime n → a ^ m ≡ 1 [MOD n]}
      (ArithmeticFunction.carmichael n) :=
  ⟨⟨carmichael_pos, carmichael_dvd_iff_forall_coprime_pow_modEq_one.mp dvd_rfl⟩,
    fun _ ⟨hm_pos, hm_mod⟩ ↦
      Nat.le_of_dvd hm_pos (carmichael_dvd_iff_forall_coprime_pow_modEq_one.mpr hm_mod)⟩

/-! ### 2. Modular Vertex Order, Graph Period, and Carmichael Divisibility -/

section GraphPeriod

/-- The multiplicative order $T_v = \mathrm{ord}_n(f_0(v))$ of the vertex label `f₀ v` in the unit
group $(\mathbb{Z}/n\mathbb{Z})^\times$. -/
noncomputable def vertexOrderMod {V : Type*} (n : ℕ) (f₀ : V → (ZMod n)ˣ) (v : V) : ℕ :=
  orderOf (f₀ v)

theorem vertexOrderMod_def {V : Type*} (n : ℕ) (f₀ : V → (ZMod n)ˣ) (v : V) :
    vertexOrderMod n f₀ v = orderOf (f₀ v) := by rfl

@[simp, grind =] theorem vertexOrderMod_eq_orderOf {V : Type*} (n : ℕ) (f₀ : V → (ZMod n)ˣ)
    (v : V) : vertexOrderMod n f₀ v = orderOf (f₀ v) := by rfl

/-- For every modulus `n`, every modular vertex order `vertexOrderMod n f₀ v` is strictly
positive. -/
theorem vertexOrderMod_pos {V : Type*} (n : ℕ) (f₀ : V → (ZMod n)ˣ) (v : V) :
    0 < vertexOrderMod n f₀ v :=
  (isOfFinOrder_of_finite (f₀ v)).orderOf_pos

/-- Canonical lift of a positive-integer labeling `f₀ : V → ℕ+` whose values are coprime to `n`
into a unit-valued labeling `V → (ZMod n)ˣ`. -/
@[expose] def unitLabelingOfCoprime {V : Type*} (n : ℕ) (f₀ : V → ℕ+)
    (hf : ∀ v : V, (f₀ v : ℕ).Coprime n) (v : V) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime (f₀ v : ℕ) (hf v)

theorem unitLabelingOfCoprime_def {V : Type*} (n : ℕ) (f₀ : V → ℕ+)
    (hf : ∀ v : V, (f₀ v : ℕ).Coprime n) (v : V) :
    unitLabelingOfCoprime n f₀ hf v = ZMod.unitOfCoprime (f₀ v : ℕ) (hf v) := rfl

@[simp, grind =] theorem coe_unitLabelingOfCoprime {V : Type*} (n : ℕ) (f₀ : V → ℕ+)
    (hf : ∀ v : V, (f₀ v : ℕ).Coprime n) (v : V) :
    ((unitLabelingOfCoprime n f₀ hf v : (ZMod n)ˣ) : ZMod n) = (f₀ v : ℕ) :=
  ZMod.coe_unitOfCoprime (f₀ v : ℕ) (hf v)

/-- The modular vertex order of `unitLabelingOfCoprime n f₀ hf` at `v` divides `m` if and only if
$(f_0(v))^m \equiv 1 \pmod n$. -/
theorem vertexOrderMod_unitLabelingOfCoprime_dvd_iff {V : Type*} (n : ℕ) (f₀ : V → ℕ+)
    (hf : ∀ v : V, (f₀ v : ℕ).Coprime n) (v : V) (m : ℕ) :
    vertexOrderMod n (unitLabelingOfCoprime n f₀ hf) v ∣ m ↔ (f₀ v : ℕ) ^ m ≡ 1 [MOD n] := by
  rw [vertexOrderMod_eq_orderOf, orderOf_dvd_iff_pow_eq_one, Units.ext_iff,
    Units.val_pow_eq_pow_val, coe_unitLabelingOfCoprime, Units.val_one, ← Nat.cast_pow,
    ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]

/-- For every modulus `n`, `vertexOrderMod n (unitLabelingOfCoprime n f₀ hf) v` is the least
positive integer `T` satisfying $(f_0(v))^T \equiv 1 \pmod n$. -/
theorem isLeast_vertexOrderMod_unitLabelingOfCoprime {V : Type*} (n : ℕ) (f₀ : V → ℕ+)
    (hf : ∀ v : V, (f₀ v : ℕ).Coprime n) (v : V) :
    IsLeast {T : ℕ | 0 < T ∧ (f₀ v : ℕ) ^ T ≡ 1 [MOD n]}
      (vertexOrderMod n (unitLabelingOfCoprime n f₀ hf) v) :=
  ⟨⟨vertexOrderMod_pos n (unitLabelingOfCoprime n f₀ hf) v,
      (vertexOrderMod_unitLabelingOfCoprime_dvd_iff n f₀ hf v _).mp dvd_rfl⟩,
    fun _ ⟨hT_pos, hT_mod⟩ ↦ Nat.le_of_dvd hT_pos
      ((vertexOrderMod_unitLabelingOfCoprime_dvd_iff n f₀ hf v _).mpr hT_mod)⟩

/-- The graph period $\lambda_G(n) = \mathrm{lcm}_{v \in V(G)} T_v$ of a unit-valued labeling
`f₀ : V → (ZMod n)ˣ` on a finite simple graph `G`, defined as the least common multiple of the
vertex orders `vertexOrderMod n f₀ v` across `V`. -/
noncomputable def graphPeriodMod {V : Type*} [Finite V] (_G : SimpleGraph V) (n : ℕ)
    (f₀ : V → (ZMod n)ˣ) : ℕ :=
  let _ : Fintype V := Fintype.ofFinite V
  Finset.univ.lcm (vertexOrderMod n f₀)

theorem graphPeriodMod_def {V : Type*} [Finite V] (G : SimpleGraph V) (n : ℕ)
    (f₀ : V → (ZMod n)ˣ) :
    graphPeriodMod G n f₀ =
      (let _ : Fintype V := Fintype.ofFinite V; Finset.univ.lcm (vertexOrderMod n f₀)) := by
  rfl

/-- When `V` carries a `Fintype` instance, `graphPeriodMod G n f₀` equals
`Finset.univ.lcm (vertexOrderMod n f₀)`. -/
theorem graphPeriodMod_eq_finset_lcm {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (f₀ : V → (ZMod n)ˣ) : graphPeriodMod G n f₀ = Finset.univ.lcm (vertexOrderMod n f₀) := by
  rw [graphPeriodMod_def]
  congr!

/-- Every vertex order `vertexOrderMod n f₀ v` divides `graphPeriodMod G n f₀`. -/
theorem vertexOrderMod_dvd_graphPeriodMod {V : Type*} [Finite V] (G : SimpleGraph V) (n : ℕ)
    (f₀ : V → (ZMod n)ˣ) (v : V) : vertexOrderMod n f₀ v ∣ graphPeriodMod G n f₀ := by
  cases nonempty_fintype V
  rw [graphPeriodMod_eq_finset_lcm G]
  exact Finset.dvd_lcm (Finset.mem_univ v)

/-- `graphPeriodMod G n f₀` divides `m` if and only if every vertex order divides `m`. -/
theorem graphPeriodMod_dvd_iff {V : Type*} [Finite V] (G : SimpleGraph V) (n : ℕ)
    (f₀ : V → (ZMod n)ˣ) (m : ℕ) :
    graphPeriodMod G n f₀ ∣ m ↔ ∀ v : V, vertexOrderMod n f₀ v ∣ m := by
  cases nonempty_fintype V
  rw [graphPeriodMod_eq_finset_lcm G, Finset.lcm_dvd_iff]
  simp

/-- Raising any vertex unit `f₀ v` to the graph period `graphPeriodMod G n f₀` gives `1`. -/
theorem pow_graphPeriodMod_eq_one {V : Type*} [Finite V] (G : SimpleGraph V) (n : ℕ)
    (f₀ : V → (ZMod n)ˣ) (v : V) : f₀ v ^ graphPeriodMod G n f₀ = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (vertexOrderMod_dvd_graphPeriodMod G n f₀ v)

/-- For any finite simple graph `G`, nonzero modulus `n`, and unit-valued labeling
`f₀ : V → (ZMod n)ˣ`, the graph period `graphPeriodMod G n f₀` divides the Carmichael function
`ArithmeticFunction.carmichael n`. -/
theorem graphPeriodMod_dvd_carmichael {V : Type*} [Finite V] (G : SimpleGraph V) (n : ℕ)
    [NeZero n] (f₀ : V → (ZMod n)ˣ) :
    graphPeriodMod G n f₀ ∣ ArithmeticFunction.carmichael n := by
  rw [graphPeriodMod_dvd_iff G, ArithmeticFunction.carmichael_eq_exponent (NeZero.ne n)]
  intro v
  rw [vertexOrderMod_eq_orderOf]
  exact Monoid.order_dvd_exponent (f₀ v)

/-- For every nonzero modulus `n`, `graphPeriodMod G n f₀` is strictly positive. -/
theorem graphPeriodMod_pos {V : Type*} [Finite V] (G : SimpleGraph V) (n : ℕ) [NeZero n]
    (f₀ : V → (ZMod n)ˣ) : 0 < graphPeriodMod G n f₀ :=
  Nat.pos_of_dvd_of_pos (graphPeriodMod_dvd_carmichael G n f₀) carmichael_pos

/-- If the range of `f₀ : V → (ZMod n)ˣ` generates the entire multiplicative group
$(\mathbb{Z}/n\mathbb{Z})^\times$, then `graphPeriodMod G n f₀` equals
`ArithmeticFunction.carmichael n`. -/
theorem graphPeriodMod_eq_carmichael_of_closure_eq_top {V : Type*} [Finite V] (G : SimpleGraph V)
    (n : ℕ) [NeZero n] {f₀ : V → (ZMod n)ˣ} (hgen : Subgroup.closure (Set.range f₀) = ⊤) :
    graphPeriodMod G n f₀ = ArithmeticFunction.carmichael n := by
  refine Nat.dvd_antisymm (graphPeriodMod_dvd_carmichael G n f₀) ?_
  rw [ArithmeticFunction.carmichael_eq_exponent (NeZero.ne n),
    Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro u
  have hu : u ∈ Subgroup.closure (Set.range f₀) := by rw [hgen]; exact Subgroup.mem_top u
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨v, rfl⟩
    exact pow_graphPeriodMod_eq_one G n f₀ v
  · exact one_pow _
  · intro x y _ _ hx hy
    rw [mul_pow, hx, hy, mul_one]
  · intro x _ hx
    rw [inv_pow, hx, inv_one]

/-- When a positive-integer labeling `f₀ : V → ℕ+` with labels coprime to `n` generates
$(\mathbb{Z}/n\mathbb{Z})^\times$ under `unitLabelingOfCoprime`, its graph period equals
`ArithmeticFunction.carmichael n` and every vertex power sequence `(f₀ v)^t` is periodic modulo `n`
with period `ArithmeticFunction.carmichael n`. -/
theorem graphPeriodMod_unitLabelingOfCoprime_eq_carmichael {V : Type*} [Finite V]
    (G : SimpleGraph V) (n : ℕ) [NeZero n] {f₀ : V → ℕ+}
    (hcop : ∀ v : V, (f₀ v : ℕ).Coprime n)
    (hgen : Subgroup.closure (Set.range (unitLabelingOfCoprime n f₀ hcop)) = ⊤) :
    graphPeriodMod G n (unitLabelingOfCoprime n f₀ hcop) = ArithmeticFunction.carmichael n ∧
      ∀ (v : V) (t : ℕ),
        (f₀ v : ℕ) ^ (t + ArithmeticFunction.carmichael n) ≡ (f₀ v : ℕ) ^ t [MOD n] := by
  refine ⟨graphPeriodMod_eq_carmichael_of_closure_eq_top G n hgen, fun v t ↦ ?_⟩
  have h1 : (f₀ v : ℕ) ^ ArithmeticFunction.carmichael n ≡ 1 [MOD n] :=
    carmichael_dvd_iff_forall_coprime_pow_modEq_one.mp dvd_rfl (f₀ v : ℕ) (hcop v)
  calc (f₀ v : ℕ) ^ (t + ArithmeticFunction.carmichael n)
      = (f₀ v : ℕ) ^ t * (f₀ v : ℕ) ^ ArithmeticFunction.carmichael n := pow_add _ _ _
    _ ≡ (f₀ v : ℕ) ^ t * 1 [MOD n] := h1.mul_left _
    _ = (f₀ v : ℕ) ^ t := mul_one _

/-- For a Carmichael number `n`, any unit-valued labeling `f₀ : V → (ZMod n)ˣ` on a finite simple
graph `G` whose labels generate $(\mathbb{Z}/n\mathbb{Z})^\times$ has graph period equal to
`ArithmeticFunction.carmichael n`, and this period divides `n - 1`. -/
theorem graphPeriodMod_eq_carmichael_and_dvd_sub_one_of_isCarmichael {V : Type*} [Finite V]
    (G : SimpleGraph V) {n : ℕ} (hn : n.IsCarmichael) {f₀ : V → (ZMod n)ˣ}
    (hgen : Subgroup.closure (Set.range f₀) = ⊤) :
    graphPeriodMod G n f₀ = ArithmeticFunction.carmichael n ∧ graphPeriodMod G n f₀ ∣ n - 1 := by
  have : NeZero n := ⟨hn.ne_zero⟩
  have heq := graphPeriodMod_eq_carmichael_of_closure_eq_top G n hgen
  exact ⟨heq, heq.symm ▸ hn.carmichael_dvd_sub_one⟩

end GraphPeriod

/-! ### 3. Worked Example: $n = 561 = 3 \cdot 11 \cdot 17$ on $C_3$ -/

section Carmichael561Example

/-- The unit group $(\mathbb{Z}/3\mathbb{Z})^\times$ has cardinality $2$. -/
theorem card_units_zmod_three : Nat.card (ZMod 3)ˣ = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime (by decide : Nat.Prime 3)]

/-- The unit group $(\mathbb{Z}/11\mathbb{Z})^\times$ has cardinality $10$. -/
theorem card_units_zmod_eleven : Nat.card (ZMod 11)ˣ = 10 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime (by decide : Nat.Prime 11)]

/-- The unit group $(\mathbb{Z}/17\mathbb{Z})^\times$ has cardinality $16$. -/
theorem card_units_zmod_seventeen : Nat.card (ZMod 17)ˣ = 16 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime (by decide : Nat.Prime 17)]

/-- Chinese Remainder Theorem ring isomorphism
$\mathbb{Z}/561\mathbb{Z} \simeq \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/11\mathbb{Z} \times
\mathbb{Z}/17\mathbb{Z}$ via $561 = 3 \cdot 11 \cdot 17$. -/
@[expose] def zmod561RingEquiv : ZMod 561 ≃+* ZMod 3 × ZMod 11 × ZMod 17 :=
  (ZMod.chineseRemainder (by decide : Nat.Coprime 3 187)).trans
    (RingEquiv.prodCongr (RingEquiv.refl (ZMod 3))
      (ZMod.chineseRemainder (by decide : Nat.Coprime 11 17)))

/-- Chinese Remainder Theorem multiplicative isomorphism
$(\mathbb{Z}/561\mathbb{Z})^\times \simeq (\mathbb{Z}/3\mathbb{Z})^\times \times
(\mathbb{Z}/11\mathbb{Z})^\times \times (\mathbb{Z}/17\mathbb{Z})^\times$ via $561 = 3 \cdot 11
\cdot 17$. -/
@[expose] def unitsZMod561MulEquiv :
    (ZMod 561)ˣ ≃* (ZMod 3)ˣ × (ZMod 11)ˣ × (ZMod 17)ˣ :=
  (Units.mapEquiv zmod561RingEquiv.toMulEquiv).trans
    (MulEquiv.prodUnits.trans
      (MulEquiv.prodCongr (MulEquiv.refl (ZMod 3)ˣ) MulEquiv.prodUnits))

private lemma unitsZMod561MulEquiv_unitOfCoprime (a : ℕ) (ha : a.Coprime 561)
    (h3 : a.Coprime 3) (h11 : a.Coprime 11) (h17 : a.Coprime 17) :
    unitsZMod561MulEquiv (ZMod.unitOfCoprime a ha) =
      (ZMod.unitOfCoprime a h3, ZMod.unitOfCoprime a h11, ZMod.unitOfCoprime a h17) := by
  have hring : zmod561RingEquiv (a : ZMod 561) = ((a : ZMod 3), (a : ZMod 11), (a : ZMod 17)) :=
    map_natCast zmod561RingEquiv a
  refine Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · rw [ZMod.coe_unitOfCoprime]; exact congrArg Prod.fst hring
  · rw [ZMod.coe_unitOfCoprime]; exact congrArg (fun p ↦ p.2.1) hring
  · rw [ZMod.coe_unitOfCoprime]; exact congrArg (fun p ↦ p.2.2) hring

/-- The least common multiple $\mathrm{lcm}(2, \mathrm{lcm}(10, 16))$ of the three prime-factor
unit orders equals $80$. -/
theorem lcm_two_ten_sixteen : Nat.lcm 2 (Nat.lcm 10 16) = 80 := by decide

/-- The Carmichael exponent $80 = \lambda(561)$ divides $561 - 1 = 560$. -/
theorem eighty_dvd_560 : 80 ∣ 561 - 1 := by decide

/-- $561 = 3 \cdot 11 \cdot 17$ is a Carmichael number (`Tonapi.tex:611`). -/
theorem isCarmichael_561 : Nat.IsCarmichael 561 := Nat.isLeast_isCarmichael_561.1

/-- Concrete initial labeling `![188, 409, 1057]` of the $3$-cycle `cycleGraph 3`, lifting under
the Chinese Remainder Theorem to the factorwise primitive roots $(2, 1, 1)$, $(1, 2, 1)$, and
$(1, 1, 3)$ in $(\mathbb{Z}/3\mathbb{Z})^\times \times (\mathbb{Z}/11\mathbb{Z})^\times \times
(\mathbb{Z}/17\mathbb{Z})^\times$. -/
@[expose] def c3Carmichael561Labeling : Fin 3 → ℕ+ := ![188, 409, 1057]

theorem c3Carmichael561Labeling_def : c3Carmichael561Labeling = ![188, 409, 1057] := rfl
@[simp] theorem c3Carmichael561Labeling_zero : c3Carmichael561Labeling 0 = 188 := rfl
@[simp] theorem c3Carmichael561Labeling_one : c3Carmichael561Labeling 1 = 409 := rfl
@[simp] theorem c3Carmichael561Labeling_two : c3Carmichael561Labeling 2 = 1057 := rfl

/-- `c3Carmichael561Labeling` is a valid static coprime labeling of `cycleGraph 3`. -/
theorem isCoprimeLabeling_c3Carmichael561Labeling :
    (cycleGraph 3).IsCoprimeLabeling c3Carmichael561Labeling := by
  rw [isCoprimeLabeling_iff]
  refine ⟨fun i j hij ↦ ?_, fun u v hadj ↦ ?_⟩
  · have hval := congrArg PNat.val hij
    fin_cases i <;> fin_cases j <;> simp_all [c3Carmichael561Labeling]
  · have hne : u ≠ v := (cycleGraph 3).ne_of_adj hadj
    rw [← PNat.coprime_coe]
    fin_cases u <;> fin_cases v
    all_goals first | exact (hne rfl).elim | decide

/-- Every label in `c3Carmichael561Labeling` is coprime to $561$. -/
theorem coprime_561_c3Carmichael561Labeling (v : Fin 3) :
    (c3Carmichael561Labeling v : ℕ).Coprime 561 := by
  fin_cases v <;> decide

/-- Unit-group lift of `c3Carmichael561Labeling` into `(ZMod 561)ˣ`. -/
@[expose] def c3Carmichael561Units : Fin 3 → (ZMod 561)ˣ :=
  unitLabelingOfCoprime 561 c3Carmichael561Labeling coprime_561_c3Carmichael561Labeling

theorem c3Carmichael561Units_def :
    c3Carmichael561Units =
      unitLabelingOfCoprime 561 c3Carmichael561Labeling coprime_561_c3Carmichael561Labeling := rfl

@[simp, grind =] theorem coe_c3Carmichael561Units (v : Fin 3) :
    ((c3Carmichael561Units v : (ZMod 561)ˣ) : ZMod 561) = (c3Carmichael561Labeling v : ℕ) :=
  coe_unitLabelingOfCoprime 561 c3Carmichael561Labeling coprime_561_c3Carmichael561Labeling v

/-- The three vertex units of `c3Carmichael561Units` generate the entire multiplicative group
$(\mathbb{Z}/561\mathbb{Z})^\times$ of order $320$. -/
theorem closure_range_c3Carmichael561Units :
    Subgroup.closure (Set.range c3Carmichael561Units) = ⊤ := by
  let g₁ : (ZMod 3)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let g₂ : (ZMod 11)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let g₃ : (ZMod 17)ˣ := ZMod.unitOfCoprime 3 (by decide)
  have hg₁ : ∀ x : (ZMod 3)ˣ, ∃ k : Fin 2, g₁ ^ k.val = x := by decide
  have hg₂ : ∀ x : (ZMod 11)ˣ, ∃ k : Fin 10, g₂ ^ k.val = x := by decide
  have hg₃ : ∀ x : (ZMod 17)ˣ, ∃ k : Fin 16, g₃ ^ k.val = x := by decide
  have hu₀ : unitsZMod561MulEquiv (c3Carmichael561Units 0) = (g₁, 1, 1) := by
    rw [c3Carmichael561Units_def, unitLabelingOfCoprime_def]
    refine (unitsZMod561MulEquiv_unitOfCoprime 188 _ (by decide) (by decide) (by decide)).trans ?_
    refine Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) (Units.ext ?_)) <;> decide
  have hu₁ : unitsZMod561MulEquiv (c3Carmichael561Units 1) = (1, g₂, 1) := by
    rw [c3Carmichael561Units_def, unitLabelingOfCoprime_def]
    refine (unitsZMod561MulEquiv_unitOfCoprime 409 _ (by decide) (by decide) (by decide)).trans ?_
    refine Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) (Units.ext ?_)) <;> decide
  have hu₂ : unitsZMod561MulEquiv (c3Carmichael561Units 2) = (1, 1, g₃) := by
    rw [c3Carmichael561Units_def, unitLabelingOfCoprime_def]
    refine (unitsZMod561MulEquiv_unitOfCoprime 1057 _ (by decide) (by decide) (by decide)).trans ?_
    refine Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) (Units.ext ?_)) <;> decide
  rw [eq_top_iff]
  intro u _
  obtain ⟨k₁, hk₁⟩ := hg₁ (unitsZMod561MulEquiv u).1
  obtain ⟨k₂, hk₂⟩ := hg₂ (unitsZMod561MulEquiv u).2.1
  obtain ⟨k₃, hk₃⟩ := hg₃ (unitsZMod561MulEquiv u).2.2
  have himg : unitsZMod561MulEquiv
      (c3Carmichael561Units 0 ^ k₁.val * c3Carmichael561Units 1 ^ k₂.val *
        c3Carmichael561Units 2 ^ k₃.val) = unitsZMod561MulEquiv u := by
    simp only [map_mul, map_pow, hu₀, hu₁, hu₂, Prod.pow_mk, one_pow, Prod.mk_mul_mk, mul_one,
      one_mul, hk₁, hk₂, hk₃]
  rw [← unitsZMod561MulEquiv.injective himg]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
  · exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self 0)) _
  · exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self 1)) _
  · exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self 2)) _

/-- The graph period of `c3Carmichael561Units` on `cycleGraph 3` modulo $561$ equals $80$. -/
theorem graphPeriodMod_c3Carmichael561Units :
    graphPeriodMod (cycleGraph 3) 561 c3Carmichael561Units = 80 :=
  (graphPeriodMod_eq_carmichael_of_closure_eq_top (cycleGraph 3) 561
    closure_range_c3Carmichael561Units).trans Nat.carmichael_561

/-- The graph period of `c3Carmichael561Units` on `cycleGraph 3` modulo $561$ equals
$\lambda(561)$ and divides $561 - 1 = 560$ (`Tonapi.tex:613–621`). -/
theorem graphPeriodMod_c3Carmichael561Units_and_dvd_560 :
    graphPeriodMod (cycleGraph 3) 561 c3Carmichael561Units =
        ArithmeticFunction.carmichael 561 ∧
      graphPeriodMod (cycleGraph 3) 561 c3Carmichael561Units ∣ 561 - 1 :=
  graphPeriodMod_eq_carmichael_and_dvd_sub_one_of_isCarmichael (cycleGraph 3)
    isCarmichael_561 closure_range_c3Carmichael561Units

/-- Period-$80$ congruence modulo $561$ for pure exponential powers of `c3Carmichael561Labeling`:
$(f_0(v))^{t + 80} \equiv (f_0(v))^t \pmod{561}$ for every vertex $v \in V(C_3)$ and $t \ge 0$. -/
theorem c3Carmichael561Labeling_pow_add_eighty_modEq (v : Fin 3) (t : ℕ) :
    (c3Carmichael561Labeling v : ℕ) ^ (t + 80) ≡ (c3Carmichael561Labeling v : ℕ) ^ t [MOD 561] := by
  have hper := (graphPeriodMod_unitLabelingOfCoprime_eq_carmichael (cycleGraph 3) 561
    coprime_561_c3Carmichael561Labeling closure_range_c3Carmichael561Units).2 v t
  rwa [Nat.carmichael_561] at hper

private lemma carmichael_80_eq_four : ArithmeticFunction.carmichael 80 = 4 := by
  rw [show (80 : ℕ) = 2 ^ 4 * 5 from rfl, ArithmeticFunction.carmichael_mul (by decide),
    ArithmeticFunction.carmichael_two_pow_of_ne_two (by decide),
    ArithmeticFunction.carmichael_of_prime (by decide)]
  decide

private lemma unit_zmod561_pow_eq_of_modEq_eighty (u : (ZMod 561)ˣ) {a b : ℕ}
    (hab : a ≡ b [MOD 80]) : u ^ a = u ^ b := by
  have hu80 : u ^ 80 = 1 := by
    rw [← Nat.carmichael_561]
    exact ArithmeticFunction.pow_carmichael u
  have hmod : ∀ m : ℕ, u ^ m = u ^ (m % 80) := fun m ↦ by
    conv_lhs => rw [← Nat.mod_add_div m 80, pow_add, pow_mul, hu80, one_pow, mul_one]
  rw [hmod a, hmod b, hab]

/-- Period-$80$ congruence modulo $561$ for iterated `k`-th power maps when $\gcd(k, 80) = 1$:
$(f_0(v))^{k^{t + 80}} \equiv (f_0(v))^{k^t} \pmod{561}$ for every $v \in V(C_3)$ and $t \ge 0$. -/
theorem c3Carmichael561Labeling_power_iter_add_eighty_modEq {k : ℕ} (hk : k.Coprime 80)
    (v : Fin 3) (t : ℕ) :
    (c3Carmichael561Labeling v : ℕ) ^ (k ^ (t + 80)) ≡
      (c3Carmichael561Labeling v : ℕ) ^ (k ^ t) [MOD 561] := by
  have hk80 : k ^ 80 ≡ 1 [MOD 80] :=
    carmichael_dvd_iff_forall_coprime_pow_modEq_one.mp
      (by rw [carmichael_80_eq_four]; decide) k hk
  have hexp : k ^ (t + 80) ≡ k ^ t [MOD 80] := by
    calc k ^ (t + 80) = k ^ t * k ^ 80 := pow_add k t 80
      _ ≡ k ^ t * 1 [MOD 80] := hk80.mul_left _
      _ = k ^ t := mul_one _
  have hu := unit_zmod561_pow_eq_of_modEq_eighty (c3Carmichael561Units v) hexp
  have hval := congrArg Units.val hu
  simp only [Units.val_pow_eq_pow_val, coe_c3Carmichael561Units] at hval
  exact (ZMod.natCast_eq_natCast_iff _ _ 561).mp (by simpa [Nat.cast_pow] using hval)

/-- Under `powerDCLMap k` with $\gcd(k, 80) = 1$, the dynamic coprime labeling of
`cycleGraph 3` generated from `c3Carmichael561Labeling` satisfies
$f_{t + 80}(v) \equiv f_t(v) \pmod{561}$ for all $v \in V(C_3)$ and $t \ge 0$. -/
theorem evolveLabeling_powerDCLMap_c3Carmichael561Labeling_modEq {k : ℕ} (hk : k.Coprime 80)
    (v : Fin 3) (t : ℕ) :
    (evolveLabeling (powerDCLMap k) c3Carmichael561Labeling (t + 80) v : ℕ) ≡
      (evolveLabeling (powerDCLMap k) c3Carmichael561Labeling t v : ℕ) [MOD 561] := by
  rw [evolveLabeling_apply, evolveLabeling_apply, powerDCLMap_iterate,
    powerDCLMap_iterate, PNat.pow_coe, PNat.pow_coe]
  exact c3Carmichael561Labeling_power_iter_add_eighty_modEq hk v t

end Carmichael561Example

end Papers.arxiv_2603_22552
