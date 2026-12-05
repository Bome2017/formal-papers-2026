module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vuong Bui, Hamid Reza Daneshpajouh, Roman
   Karasev, "The mapping index through the lens of the cross-index", arXiv:2605.12909,
   https://arxiv.org/abs/2605.12909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12909.HeightCompactness
public import Papers.arxiv_2605_12909.PosetJoin
public import Papers.arxiv_2605_12909.UnionDichotomy

/-!
# Unified Union Bound, Sharpness Counterexamples, and Index Gaps (`arXiv:2605.12909`)

This module formalizes Section 3.3 (Equation (3.2), Theorem 3.17, Remark 3.18, and Remark 3.19)
of Vuong Bui, Hamid Reza Daneshpajouh, and Roman Karasev, *"The mapping index through the lens of
the cross-index"* (`arXiv:2605.12909`), all proved under standard Lean axioms.

## Main declarations

* `UnionCounterexPoset`, `isFreeAction_unionCounterexPoset`, `posetHeight_unionCounterexPoset`,
  `unionCounterexP1`, `unionCounterexP2`, `unionCounterexP1_sup_P2`, `xind_unionCounterexP1`,
  `xind_unionCounterexP2`, `xind_unionCounterexPoset`: the 7-orbit counterexample `G`-poset of
  height `2` covered by two cross-index-`0` `G`-subposets yet having `xind G P = 2` whenever `g`
  exhibits three distinct elements of `G`.
* `mu_eq_two_of_three_le_card`: `mu G = 2` for every group `G` with `3 ≤ ENat.card G`.
* `xind_union_le_mu`: unified union inequality `xind G P ≤ xind G A + mu G * (xind G B + 1)`.
* `exists_union_sharp_of_three_le_card`: for `3 ≤ ENat.card G` and `n ≤ m`, an explicit free
  `G`-poset `Q = Q₁ ⊔ Q₂` attaining `xind G Q₁ = m`, `xind G Q₂ = n`, and `xind G Q = m + 2(n+1)`.
* `topInd_unionCounterexPoset`: `topInd G (orderComplex (UnionCounterexPoset G g)) = 1`.
* `sind_unionCounterexPoset`, `xind_and_sind_iteratedJoin_unionCounterexPoset`,
  `exists_poset_xind_minus_sind_ge`: `sind G (orderComplex (UnionCounterexPoset G g)) = 1`, bounds
  on iterated joins `Q = P^{*n}`, and arbitrarily large gaps `xind G Q - sind G (orderComplex Q)`.

## Source correspondence

* `stabilmain.tex` §3.3 Eq. (3.2) (`unified inequality`, lines 1043–1047): `xind_union_le_mu`.
* `stabilmain.tex` §3.3 Thm 3.17 (`Thm: mu(G)=2 & large gap`, Fig. 4, lines 1071–1127):
  `UnionCounterexPoset`, `xind_unionCounterexPoset`, `mu_eq_two_of_three_le_card`,
  `exists_union_sharp_of_three_le_card`.
* `stabilmain.tex` §3.3 Rem 3.18 (`remark: final`, lines 1129–1142):
  `posetHeight_unionCounterexPoset`, `topInd_unionCounterexPoset`.
* `stabilmain.tex` §3.3 Rem 3.19 (`remark: gap between simplicial index & cross index`,
  lines 1144–1162): `sind_unionCounterexPoset`, `xind_and_sind_iteratedJoin_unionCounterexPoset`,
  `exists_poset_xind_minus_sind_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_12909

open TauCeti.AbstractSimplicialComplex (orderComplex)

universe u v

/-! ### The 7-orbit counterexample `G`-poset `UnionCounterexPoset G g` -/

/-- Seven-orbit counterexample `G`-poset built from seven disjoint copies `A, B, C₁, C₂, C₃, D, E`
of `G` (`part = 0..6`) and a triple `g : Fin 3 → G` of group elements. -/
@[ext]
structure UnionCounterexPoset (G : Type u) (g : Fin 3 → G) where
  /-- Group coordinate (`sign`) in `G`. -/
  sign : G
  /-- Orbit component index (`0 = A`, `1 = B`, `2..4 = C₁..C₃`, `5 = D`, `6 = E`). -/
  part : Fin 7
  deriving DecidableEq

/-- Finiteness of `UnionCounterexPoset G g` when `G` is finite. -/
instance instFiniteUnionCounterexPoset (G : Type u) [Finite G] (g : Fin 3 → G) :
    Finite (UnionCounterexPoset G g) :=
  Finite.of_equiv (G × Fin 7)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.sign, x.part)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Nonemptiness of `UnionCounterexPoset G g` when `G` is nonempty. -/
instance instNonemptyUnionCounterexPoset (G : Type u) [Nonempty G] (g : Fin 3 → G) :
    Nonempty (UnionCounterexPoset G g) :=
  ⟨⟨Classical.arbitrary G, 0⟩⟩

/-- Orbit index of the middle-layer component `Cᵢ` (`i : Fin 3`) in `UnionCounterexPoset G g`. -/
def UnionCounterexPoset.cPart (i : Fin 3) : Fin 7 :=
  ⟨2 + i.1, by omega⟩

/-- Generating cover relations (`A → Cᵢ`, `B → Cᵢ`, `Cᵢ → D`, `Cᵢ → E`) defining the partial
order on `UnionCounterexPoset G g`. -/
inductive UnionCounterexPoset.Cover {G : Type u} [Group G] (g : Fin 3 → G) :
    UnionCounterexPoset G g → UnionCounterexPoset G g → Prop
  | a_to_c (x : G) (i : Fin 3) :
      UnionCounterexPoset.Cover g ⟨x, 0⟩ ⟨x * g i, UnionCounterexPoset.cPart i⟩
  | b_to_c (x : G) (i : Fin 3) :
      UnionCounterexPoset.Cover g ⟨x, 1⟩ ⟨x, UnionCounterexPoset.cPart i⟩
  | c_to_d (x : G) (i : Fin 3) :
      UnionCounterexPoset.Cover g ⟨x, UnionCounterexPoset.cPart i⟩ ⟨x, 5⟩
  | c_to_e (x : G) (i : Fin 3) :
      UnionCounterexPoset.Cover g ⟨x, UnionCounterexPoset.cPart i⟩ ⟨x * (g i)⁻¹, 6⟩

/-- Strict order relation on `UnionCounterexPoset G g` obtained as the transitive closure of
`UnionCounterexPoset.Cover`. -/
def UnionCounterexPoset.Lt {G : Type u} [Group G] (g : Fin 3 → G)
    (x y : UnionCounterexPoset G g) : Prop :=
  UnionCounterexPoset.Cover g x y ∨
    ∃ z, UnionCounterexPoset.Cover g x z ∧ UnionCounterexPoset.Cover g z y

private def partLevel : Fin 7 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 2

private lemma partLevel_le_two (p : Fin 7) : partLevel p ≤ 2 := by
  fin_cases p <;> decide

private lemma cPart_injective : Function.Injective UnionCounterexPoset.cPart := fun i j h ↦ by
  have hv := congrArg Fin.val h
  simp only [UnionCounterexPoset.cPart] at hv
  exact Fin.ext (by omega)

private lemma cover_partLevel {G : Type u} [Group G] {g : Fin 3 → G}
    {x y : UnionCounterexPoset G g} (h : UnionCounterexPoset.Cover g x y) :
    partLevel x.part + 1 = partLevel y.part := by
  cases h with
  | a_to_c _ i => fin_cases i <;> rfl
  | b_to_c _ i => fin_cases i <;> rfl
  | c_to_d _ i => fin_cases i <;> rfl
  | c_to_e _ i => fin_cases i <;> rfl

private lemma unionCounterexLt_partLevel {G : Type u} [Group G] {g : Fin 3 → G}
    {x y : UnionCounterexPoset G g} (h : UnionCounterexPoset.Lt g x y) :
    partLevel x.part < partLevel y.part := by
  rcases h with h | ⟨z, hxz, hzy⟩
  · have := cover_partLevel h; omega
  · have := cover_partLevel hxz; have := cover_partLevel hzy; omega

private lemma unionCounterexLt_irrefl {G : Type u} [Group G] {g : Fin 3 → G}
    (x : UnionCounterexPoset G g) : ¬ UnionCounterexPoset.Lt g x x := fun h ↦
  lt_irrefl _ (unionCounterexLt_partLevel h)

private lemma unionCounterexLt_trans {G : Type u} [Group G] {g : Fin 3 → G}
    {x y z : UnionCounterexPoset G g} (hxy : UnionCounterexPoset.Lt g x y)
    (hyz : UnionCounterexPoset.Lt g y z) : UnionCounterexPoset.Lt g x z := by
  have h1 := unionCounterexLt_partLevel hxy
  have h2 := unionCounterexLt_partLevel hyz
  have hz := partLevel_le_two z.part
  rcases hxy with hxy | ⟨u, hxu, huy⟩
  · rcases hyz with hyz | ⟨v, hyv, hvz⟩
    · exact Or.inr ⟨y, hxy, hyz⟩
    · have := cover_partLevel hxy
      have := cover_partLevel hyv
      have := cover_partLevel hvz
      omega
  · have := cover_partLevel hxu
    have := cover_partLevel huy
    omega

/-- Partial order on `UnionCounterexPoset G g` generated by the cover relations `A → Cᵢ`,
`B → Cᵢ`, `Cᵢ → D`, and `Cᵢ → E`. -/
instance instPartialOrderUnionCounterexPoset (G : Type u) [Group G] (g : Fin 3 → G) :
    PartialOrder (UnionCounterexPoset G g) where
  le x y := x = y ∨ UnionCounterexPoset.Lt g x y
  lt x y := UnionCounterexPoset.Lt g x y
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (unionCounterexLt_trans hxy hyz)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact False.elim (unionCounterexLt_irrefl x (unionCounterexLt_trans hxy hyx))
  lt_iff_le_not_ge x y := by
    refine ⟨fun h ↦ ⟨Or.inr h, ?_⟩, fun ⟨hle, hnge⟩ ↦ ?_⟩
    · rintro (rfl | hge)
      · exact unionCounterexLt_irrefl _ h
      · exact unionCounterexLt_irrefl _ (unionCounterexLt_trans h hge)
    · rcases hle with rfl | h
      · exact False.elim (hnge (Or.inl rfl))
      · exact h

/-- Left scalar action of `G` on `UnionCounterexPoset G g` by multiplication on the `sign`
coordinate. -/
instance instSMulUnionCounterexPoset (G : Type u) [SMul G G] (g : Fin 3 → G) :
    SMul G (UnionCounterexPoset G g) where
  smul h x := ⟨h • x.sign, x.part⟩

@[simp]
theorem UnionCounterexPoset.smul_sign {G : Type u} [SMul G G] {g : Fin 3 → G} (h : G)
    (x : UnionCounterexPoset G g) : (h • x).sign = h • x.sign :=
  rfl

@[simp]
theorem UnionCounterexPoset.smul_part {G : Type u} [SMul G G] {g : Fin 3 → G} (h : G)
    (x : UnionCounterexPoset G g) : (h • x).part = x.part :=
  rfl

/-- Left `MulAction` of `G` on `UnionCounterexPoset G g`. -/
instance instMulActionUnionCounterexPoset (G : Type u) [Monoid G] (g : Fin 3 → G) :
    MulAction G (UnionCounterexPoset G g) where
  one_smul x := by ext <;> simp
  mul_smul h k x := by ext <;> simp [mul_assoc]

private lemma cover_smul {G : Type u} [Group G] {g : Fin 3 → G} (h : G)
    {x y : UnionCounterexPoset G g} (hxy : UnionCounterexPoset.Cover g x y) :
    UnionCounterexPoset.Cover g (h • x) (h • y) := by
  have hsmul : ∀ (a : G) (z : UnionCounterexPoset G g), a • z = ⟨a * z.sign, z.part⟩ :=
    fun _ _ ↦ rfl
  cases hxy with
  | a_to_c x i =>
    simpa [hsmul, mul_assoc] using UnionCounterexPoset.Cover.a_to_c (g := g) (h * x) i
  | b_to_c x i =>
    simpa [hsmul] using UnionCounterexPoset.Cover.b_to_c (g := g) (h * x) i
  | c_to_d x i =>
    simpa [hsmul] using UnionCounterexPoset.Cover.c_to_d (g := g) (h * x) i
  | c_to_e x i =>
    simpa [hsmul, mul_assoc] using UnionCounterexPoset.Cover.c_to_e (g := g) (h * x) i

/-- Order covariance of the `G`-action on `UnionCounterexPoset G g`. -/
instance instCovariantLEUnionCounterexPoset (G : Type u) [Group G] (g : Fin 3 → G) :
    CovariantClass G (UnionCounterexPoset G g) (· • ·) (· ≤ ·) where
  elim h x y hxy := by
    rcases hxy with rfl | hlt
    · exact Or.inl rfl
    · refine Or.inr ?_
      rcases hlt with hcov | ⟨z, hxz, hzy⟩
      · exact Or.inl (cover_smul h hcov)
      · exact Or.inr ⟨h • z, cover_smul h hxz, cover_smul h hzy⟩

/-- Cover relation `A → Cᵢ`: `⟨x, 0⟩ < ⟨x * g i, UnionCounterexPoset.cPart i⟩`. -/
theorem UnionCounterexPoset.a_lt_c {G : Type u} [Group G] {g : Fin 3 → G} (x : G) (i : Fin 3) :
    (⟨x, 0⟩ : UnionCounterexPoset G g) < ⟨x * g i, UnionCounterexPoset.cPart i⟩ :=
  Or.inl (UnionCounterexPoset.Cover.a_to_c x i)

/-- Cover relation `B → Cᵢ`: `⟨x, 1⟩ < ⟨x, UnionCounterexPoset.cPart i⟩`. -/
theorem UnionCounterexPoset.b_lt_c {G : Type u} [Group G] {g : Fin 3 → G} (x : G) (i : Fin 3) :
    (⟨x, 1⟩ : UnionCounterexPoset G g) < ⟨x, UnionCounterexPoset.cPart i⟩ :=
  Or.inl (UnionCounterexPoset.Cover.b_to_c x i)

/-- Cover relation `Cᵢ → D`: `⟨x, UnionCounterexPoset.cPart i⟩ < ⟨x, 5⟩`. -/
theorem UnionCounterexPoset.c_lt_d {G : Type u} [Group G] {g : Fin 3 → G} (x : G) (i : Fin 3) :
    (⟨x, UnionCounterexPoset.cPart i⟩ : UnionCounterexPoset G g) < ⟨x, 5⟩ :=
  Or.inl (UnionCounterexPoset.Cover.c_to_d x i)

/-- Cover relation `Cᵢ → E`: `⟨x, UnionCounterexPoset.cPart i⟩ < ⟨x * (g i)⁻¹, 6⟩`. -/
theorem UnionCounterexPoset.c_lt_e {G : Type u} [Group G] {g : Fin 3 → G} (x : G) (i : Fin 3) :
    (⟨x, UnionCounterexPoset.cPart i⟩ : UnionCounterexPoset G g) < ⟨x * (g i)⁻¹, 6⟩ :=
  Or.inl (UnionCounterexPoset.Cover.c_to_e x i)

/-- Freeness of the `G`-action on `UnionCounterexPoset G g`. -/
theorem isFreeAction_unionCounterexPoset (G : Type u) [Group G] (g : Fin 3 → G) :
    IsFreeAction G (UnionCounterexPoset G g) := fun _ x hgx ↦
  mul_right_cancel ((congrArg UnionCounterexPoset.sign hgx).trans (one_mul x.sign).symm)

private lemma partLevel_ge_of_ltSeries {G : Type u} [Group G] {g : Fin 3 → G}
    (s : LTSeries (UnionCounterexPoset G g)) (k : ℕ) (hk : k < s.length + 1) :
    k ≤ partLevel (s ⟨k, hk⟩).part := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < s.length + 1 := Nat.lt_of_succ_lt hk
    have hlt_s : s ⟨k, hk'⟩ < s ⟨k + 1, hk⟩ :=
      s.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hlt : partLevel (s ⟨k, hk'⟩).part < partLevel (s ⟨k + 1, hk⟩).part :=
      unionCounterexLt_partLevel hlt_s
    exact Nat.succ_le_of_lt ((ih hk').trans_lt hlt)

/-- The poset height of `UnionCounterexPoset G g` is `2`. -/
@[simp]
theorem posetHeight_unionCounterexPoset (G : Type u) [Group G] (g : Fin 3 → G) :
    posetHeight (UnionCounterexPoset G g) = 2 := by
  refine le_antisymm (posetHeight_le_iff.mpr fun s ↦ ?_) ?_
  · have hge := partLevel_ge_of_ltSeries s s.length (Nat.lt_succ_self s.length)
    have hle := partLevel_le_two (s ⟨s.length, Nat.lt_succ_self s.length⟩).part
    exact Nat.cast_le.mpr (hge.trans hle)
  · let f : Fin 3 → UnionCounterexPoset G g := fun
      | 0 => ⟨1, 1⟩
      | 1 => ⟨1, UnionCounterexPoset.cPart 0⟩
      | 2 => ⟨1, 5⟩
    have hf : StrictMono f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab
      · exact UnionCounterexPoset.b_lt_c (g := g) 1 0
      · exact (UnionCounterexPoset.b_lt_c (g := g) 1 0).trans
          (UnionCounterexPoset.c_lt_d (g := g) 1 0)
      · exact UnionCounterexPoset.c_lt_d (g := g) 1 0
    let s : LTSeries (UnionCounterexPoset G g) := LTSeries.mk 2 f hf
    have hlen : (s.length : ℕ∞) = 2 := rfl
    rw [← hlen]
    exact length_le_posetHeight s

/-! ### Covering subposets `P₁ = A ⊔ E` and `P₂ = B ⊔ C₁ ⊔ C₂ ⊔ C₃ ⊔ D` -/

/-- The `G`-invariant subposet `P₁ = A ⊔ E` of `UnionCounterexPoset G g`. -/
def unionCounterexP1 (G : Type u) [Group G] (g : Fin 3 → G) :
    SubMulAction G (UnionCounterexPoset G g) where
  carrier := { x | x.part = 0 ∨ x.part = 6 }
  smul_mem' _ _ hx := hx

@[simp]
theorem mem_unionCounterexP1_iff (G : Type u) [Group G] (g : Fin 3 → G)
    {x : UnionCounterexPoset G g} :
    x ∈ unionCounterexP1 G g ↔ x.part = 0 ∨ x.part = 6 :=
  Iff.rfl

/-- The `G`-invariant subposet `P₂ = B ⊔ C₁ ⊔ C₂ ⊔ C₃ ⊔ D` of `UnionCounterexPoset G g`. -/
def unionCounterexP2 (G : Type u) [Group G] (g : Fin 3 → G) :
    SubMulAction G (UnionCounterexPoset G g) where
  carrier := { x | x.part = 1 ∨ x.part = 2 ∨ x.part = 3 ∨ x.part = 4 ∨ x.part = 5 }
  smul_mem' _ _ hx := hx

@[simp]
theorem mem_unionCounterexP2_iff (G : Type u) [Group G] (g : Fin 3 → G)
    {x : UnionCounterexPoset G g} :
    x ∈ unionCounterexP2 G g ↔
      x.part = 1 ∨ x.part = 2 ∨ x.part = 3 ∨ x.part = 4 ∨ x.part = 5 :=
  Iff.rfl

/-- `P₁` and `P₂` cover `UnionCounterexPoset G g`. -/
theorem unionCounterexP1_sup_P2 (G : Type u) [Group G] (g : Fin 3 → G) :
    unionCounterexP1 G g ⊔ unionCounterexP2 G g = ⊤ := by
  refine SetLike.ext fun x ↦ iff_true_intro ?_
  change x ∈ unionCounterexP1 G g ∨ x ∈ unionCounterexP2 G g
  rcases x with ⟨_, p⟩
  fin_cases p <;> simp

/-- `P₁` and `P₂` are disjoint `G`-invariant subposets of `UnionCounterexPoset G g`. -/
theorem disjoint_unionCounterexP1_P2 (G : Type u) [Group G] (g : Fin 3 → G) :
    Disjoint (unionCounterexP1 G g) (unionCounterexP2 G g) := by
  rw [disjoint_iff]
  refine SetLike.ext fun x ↦ ⟨fun hx ↦ ?_, False.elim⟩
  rcases hx with ⟨hx1, hx2⟩
  change x.part = 0 ∨ x.part = 6 at hx1
  change x.part = 1 ∨ x.part = 2 ∨ x.part = 3 ∨ x.part = 4 ∨ x.part = 5 at hx2
  rcases hx1 with h | h <;> simp [h] at hx2

private lemma cover_sign_eq_of_ne {G : Type u} [Group G] {g : Fin 3 → G}
    {x y : UnionCounterexPoset G g} (h : UnionCounterexPoset.Cover g x y)
    (hx0 : x.part ≠ 0) (hy6 : y.part ≠ 6) : x.sign = y.sign := by
  cases h with
  | a_to_c => exact False.elim (hx0 rfl)
  | b_to_c => rfl
  | c_to_d => rfl
  | c_to_e => exact False.elim (hy6 rfl)

private lemma cover_from_zero {G : Type u} [Group G] {g : Fin 3 → G}
    {x : G} {z : UnionCounterexPoset G g}
    (h : UnionCounterexPoset.Cover g ⟨x, 0⟩ z) :
    ∃ i : Fin 3, z = ⟨x * g i, UnionCounterexPoset.cPart i⟩ := by
  generalize h0 : (⟨x, 0⟩ : UnionCounterexPoset G g) = u at h
  cases h with
  | a_to_c a i =>
    obtain ⟨rfl, _⟩ := UnionCounterexPoset.ext_iff.mp h0
    exact ⟨i, rfl⟩
  | b_to_c => cases congrArg UnionCounterexPoset.part h0
  | c_to_d _ i =>
    have hp := congrArg (fun w : UnionCounterexPoset G g ↦ w.part.1) h0
    simp [UnionCounterexPoset.cPart] at hp; omega
  | c_to_e _ i =>
    have hp := congrArg (fun w : UnionCounterexPoset G g ↦ w.part.1) h0
    simp [UnionCounterexPoset.cPart] at hp; omega

private lemma cover_to_six {G : Type u} [Group G] {g : Fin 3 → G}
    {z : UnionCounterexPoset G g} {y : G}
    (h : UnionCounterexPoset.Cover g z ⟨y, 6⟩) :
    ∃ j : Fin 3, z = ⟨y * g j, UnionCounterexPoset.cPart j⟩ := by
  generalize h6 : (⟨y, 6⟩ : UnionCounterexPoset G g) = v at h
  cases h with
  | a_to_c _ i =>
    have hp := congrArg (fun w : UnionCounterexPoset G g ↦ w.part.1) h6
    simp [UnionCounterexPoset.cPart] at hp; omega
  | b_to_c _ i =>
    have hp := congrArg (fun w : UnionCounterexPoset G g ↦ w.part.1) h6
    simp [UnionCounterexPoset.cPart] at hp; omega
  | c_to_d => cases congrArg UnionCounterexPoset.part h6
  | c_to_e b j =>
    obtain ⟨hb, _⟩ := UnionCounterexPoset.ext_iff.mp h6
    refine ⟨j, ?_⟩
    ext
    · exact eq_mul_of_mul_inv_eq hb.symm
    · rfl

private lemma p1_sign_eq {G : Type u} [Group G] {g : Fin 3 → G}
    {x y : UnionCounterexPoset G g} (hx : x.part = 0 ∨ x.part = 6)
    (hy : y.part = 0 ∨ y.part = 6) (hxy : x ≤ y) : x.sign = y.sign := by
  rcases hxy with rfl | hlt
  · rfl
  · rcases hlt with hcov | ⟨z, hxz, hzy⟩
    · have hstep := cover_partLevel hcov
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy, partLevel] at hstep
    · have h1 := cover_partLevel hxz
      have h2 := cover_partLevel hzy
      have hx0 : x.part = 0 := hx.resolve_right fun hx6 ↦ by
        rw [hx6] at h1; change 2 + 1 = partLevel z.part at h1
        have := partLevel_le_two z.part; omega
      have hy6 : y.part = 6 := hy.resolve_left fun hy0 ↦ by
        rw [hy0] at h2; change partLevel z.part + 1 = 0 at h2; omega
      rcases x with ⟨xs, xp⟩
      rcases y with ⟨ys, yp⟩
      dsimp only at hx0 hy6
      subst hx0; subst hy6
      obtain ⟨i, rfl⟩ := cover_from_zero hxz
      obtain ⟨j, hj⟩ := cover_to_six hzy
      have hij : i = j := cPart_injective (congrArg UnionCounterexPoset.part hj)
      subst hij
      exact mul_right_cancel (congrArg UnionCounterexPoset.sign hj)

/-- The `G`-invariant subposet `unionCounterexP1 G g` has cross-index `0`. -/
@[simp]
theorem xind_unionCounterexP1 (G : Type u) [Group G] (g : Fin 3 → G) :
    xind G (unionCounterexP1 G g) = 0 :=
  xind_eq_zero_iff_exists_constSign.mpr
    ⟨fun p ↦ p.1.sign, fun x y hxy ↦
      p1_sign_eq ((mem_unionCounterexP1_iff G g).mp x.2)
        ((mem_unionCounterexP1_iff G g).mp y.2) hxy,
      fun _ _ ↦ rfl⟩

/-- The `G`-invariant subposet `unionCounterexP2 G g` has cross-index `0`. -/
@[simp]
theorem xind_unionCounterexP2 (G : Type u) [Group G] (g : Fin 3 → G) :
    xind G (unionCounterexP2 G g) = 0 := by
  refine xind_eq_zero_iff_exists_constSign.mpr ⟨fun p ↦ p.1.sign, fun x y hxy ↦ ?_,
    fun _ _ ↦ rfl⟩
  have hx0 : x.1.part ≠ 0 := fun h ↦ by
    have hx := (mem_unionCounterexP2_iff G g).mp x.2
    simp [h] at hx
  have hy6 : y.1.part ≠ 6 := fun h ↦ by
    have hy := (mem_unionCounterexP2_iff G g).mp y.2
    simp [h] at hy
  rcases hxy with heq | hlt
  · exact congrArg UnionCounterexPoset.sign heq
  · rcases hlt with hcov | ⟨z, hxz, hzy⟩
    · exact cover_sign_eq_of_ne hcov hx0 hy6
    · have h1 := cover_partLevel hxz
      have h2 := cover_partLevel hzy
      have hle := partLevel_le_two y.1.part
      have hz0 : z.part ≠ 0 := fun h ↦ by rw [h] at h1; change _ + 1 = 0 at h1; omega
      have hz6 : z.part ≠ 6 := fun h ↦ by rw [h] at h2; change 2 + 1 = _ at h2; omega
      exact (cover_sign_eq_of_ne hxz hx0 hz6).trans (cover_sign_eq_of_ne hzy hz0 hy6)

/-- When `g : Fin 3 → G` is injective, there is no `G`-equivariant monotone map from
`UnionCounterexPoset G g` to `CrossTarget G 1`. -/
theorem isEmpty_equivariantOrderHom_unionCounterexPoset_one {G : Type u} [Group G]
    {g : Fin 3 → G} (hg : Function.Injective g) :
    IsEmpty (EquivariantOrderHom G (UnionCounterexPoset G g) (CrossTarget G 1)) := by
  refine ⟨fun ψ ↦ ?_⟩
  let c := UnionCounterexPoset.cPart
  have hval_orbit : ∀ (h : G) (k : Fin 7), (ψ ⟨h, k⟩).val = (ψ ⟨1, k⟩).val := fun h k ↦ by
    have heq : (⟨h, k⟩ : UnionCounterexPoset G g) = h • ⟨1, k⟩ := by ext <;> simp
    rw [heq, ψ.map_smul, CrossTarget.smul_val]
  have hcard : Fintype.card (Fin 2) < Fintype.card (Fin 3) := by simp
  obtain ⟨i, j, hij, hval_ij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin 3 ↦ (ψ ⟨1, c k⟩).val) hcard
  have hzero : ∀ {p q : UnionCounterexPoset G g},
      p ≤ q → (ψ q).val = 0 → ψ p = ψ q := fun {p q} hpq hq0 ↦ by
    have hle := CrossTarget.val_mono (ψ.monotone hpq)
    rw [hq0] at hle
    exact CrossTarget.eq_of_le_of_val_eq (ψ.monotone hpq) ((Fin.le_zero_iff.mp hle).trans hq0.symm)
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hone : ∀ {p q : UnionCounterexPoset G g},
      p ≤ q → (ψ p).val = 1 → ψ p = ψ q := fun {p q} hpq hp1 ↦ by
    have hle : (1 : Fin 2) ≤ (ψ q).val := hp1 ▸ CrossTarget.val_mono (ψ.monotone hpq)
    have hq1 : (ψ q).val = 1 := by
      rcases hfin2 (ψ q).val with h0 | h1
      · rw [h0] at hle
        exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hle)
      · exact h1
    exact CrossTarget.eq_of_le_of_val_eq (ψ.monotone hpq) (hp1.trans hq1.symm)
  rcases hfin2 (ψ ⟨1, c i⟩).val with hv | hv
  · have hvi : ∀ h : G, (ψ ⟨h, c i⟩).val = 0 := fun h ↦ (hval_orbit h (c i)).trans hv
    have hvj : ∀ h : G, (ψ ⟨h, c j⟩).val = 0 := fun h ↦
      (hval_orbit h (c j)).trans (hval_ij.symm.trans hv)
    have h1 : ψ ⟨1, 0⟩ = ψ ⟨g j, c j⟩ :=
      hzero (by simpa using (UnionCounterexPoset.a_lt_c (g := g) 1 j).le) (hvj (g j))
    have h2 : ψ ⟨g j, 1⟩ = ψ ⟨g j, c j⟩ :=
      hzero (UnionCounterexPoset.b_lt_c (g := g) (g j) j).le (hvj (g j))
    have h3 : ψ ⟨g j, 1⟩ = ψ ⟨g j, c i⟩ :=
      hzero (UnionCounterexPoset.b_lt_c (g := g) (g j) i).le (hvi (g j))
    have h4 : ψ ⟨g j * (g i)⁻¹, 0⟩ = ψ ⟨g j, c i⟩ :=
      hzero (by simpa [mul_assoc] using
        (UnionCounterexPoset.a_lt_c (g := g) (g j * (g i)⁻¹) i).le) (hvi (g j))
    have heq_ψ : ψ ⟨g j * (g i)⁻¹, 0⟩ = ψ ⟨1, 0⟩ :=
      h4.trans (h3.symm.trans (h2.trans h1.symm))
    have hsmul : (⟨g j * (g i)⁻¹, 0⟩ : UnionCounterexPoset G g) =
        (g j * (g i)⁻¹) • ⟨1, 0⟩ := by
      ext <;> simp
    rw [hsmul, ψ.map_smul] at heq_ψ
    have hone_eq := isFreeAction_crossTarget G 1 heq_ψ
    exact hij (hg (mul_inv_eq_one.mp hone_eq).symm)
  · have hvi : ∀ h : G, (ψ ⟨h, c i⟩).val = 1 := fun h ↦ (hval_orbit h (c i)).trans hv
    have hvj : ∀ h : G, (ψ ⟨h, c j⟩).val = 1 := fun h ↦
      (hval_orbit h (c j)).trans (hval_ij.symm.trans hv)
    have h1 : ψ ⟨1, c j⟩ = ψ ⟨1, 5⟩ :=
      hone (UnionCounterexPoset.c_lt_d (g := g) 1 j).le (hvj 1)
    have h2 : ψ ⟨1, c i⟩ = ψ ⟨1, 5⟩ :=
      hone (UnionCounterexPoset.c_lt_d (g := g) 1 i).le (hvi 1)
    have h3 : ψ ⟨1, c i⟩ = ψ ⟨(g i)⁻¹, 6⟩ :=
      hone (by simpa using (UnionCounterexPoset.c_lt_e (g := g) 1 i).le) (hvi 1)
    have h4 : ψ ⟨(g i)⁻¹ * g j, c j⟩ = ψ ⟨(g i)⁻¹, 6⟩ :=
      hone (by simpa [mul_assoc] using
        (UnionCounterexPoset.c_lt_e (g := g) ((g i)⁻¹ * g j) j).le) (hvj ((g i)⁻¹ * g j))
    have heq_ψ : ψ ⟨(g i)⁻¹ * g j, c j⟩ = ψ ⟨1, c j⟩ :=
      h4.trans (h3.symm.trans (h2.trans h1.symm))
    have hsmul : (⟨(g i)⁻¹ * g j, c j⟩ : UnionCounterexPoset G g) =
        ((g i)⁻¹ * g j) • ⟨1, c j⟩ := by
      ext <;> simp
    rw [hsmul, ψ.map_smul] at heq_ψ
    have hone_eq := isFreeAction_crossTarget G 1 heq_ψ
    exact hij (hg (inv_mul_eq_one.mp hone_eq))

/-- When `g : Fin 3 → G` is injective, `xind G (UnionCounterexPoset G g) = 2`. -/
@[simp]
theorem xind_unionCounterexPoset {G : Type u} [Group G] {g : Fin 3 → G}
    (hg : Function.Injective g) :
    xind G (UnionCounterexPoset G g) = 2 := by
  refine le_antisymm
    (xind_le_natCast_of_posetHeight_le (isFreeAction_unionCounterexPoset G g)
      (posetHeight_unionCounterexPoset G g).le) ?_
  rw [xind_def]
  refine le_iInf₂ fun m ⟨ψ⟩ ↦ Nat.cast_le.mpr (not_lt.mp fun hm2 ↦ ?_)
  have hm1 : m ≤ 1 := Nat.lt_succ_iff.mp hm2
  exact (isEmpty_equivariantOrderHom_unionCounterexPoset_one hg).false
    ((CrossTarget.castLE hm1).comp ψ)

/-! ### Exact value `mu G = 2` for `3 ≤ ENat.card G` and unified union inequality -/

private lemma exists_inj_fin_three {G : Type u} (hG : 3 ≤ ENat.card G) :
    ∃ g : Fin 3 → G, Function.Injective g := by
  rcases finite_or_infinite G with _ | _
  · let _ := Fintype.ofFinite G
    have hcard : Fintype.card (Fin 3) ≤ Fintype.card G := by
      rw [Fintype.card_fin, ← Nat.cast_le (α := ℕ∞), ← ENat.card_eq_coe_fintype_card]
      exact hG
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨e, e.injective⟩
  · let e : Fin 3 ↪ G :=
      (⟨Fin.val, Fin.val_injective⟩ : Fin 3 ↪ ℕ).trans (Infinite.natEmbedding G)
    exact ⟨e, e.injective⟩

/-- For every group `G` with at least three elements (`3 ≤ ENat.card G`), `mu G = 2`. -/
theorem mu_eq_two_of_three_le_card (G : Type u) [Group G] (hG : 3 ≤ ENat.card G) :
    mu G = 2 := by
  obtain ⟨g, hg⟩ := exists_inj_fin_three hG
  refine le_antisymm (mu_le_two G) ?_
  rw [← xind_unionCounterexPoset hg]
  exact xind_le_mu (isFreeAction_unionCounterexPoset G g) (unionCounterexP1_sup_P2 G g)
    (xind_unionCounterexP1 G g) (xind_unionCounterexP2 G g)

/-- Unified union inequality: for every group `G` and every `G`-poset `P` covered by two
`G`-invariant subposets `A` and `B`, `xind G P ≤ xind G A + mu G * (xind G B + 1)`. -/
theorem xind_union_le_mu {G : Type u} {P : Type v} [Group G] [PartialOrder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) :
    xind G P ≤ xind G A + mu G * (xind G B + 1) := by
  rcases subsingleton_or_nontrivial G with _ | _
  · have hx0 : xind G P = 0 := xind_eq_zero_iff_exists_constSign.mpr
      ⟨fun _ ↦ 1, fun _ _ _ ↦ rfl, fun _ _ ↦ Subsingleton.elim _ _⟩
    rw [hx0]
    exact bot_le
  · have h2 : (2 : ℕ∞) ≤ ENat.card G := by
      rcases finite_or_infinite G with _ | _
      · let _ := Fintype.ofFinite G
        rw [ENat.card_eq_coe_fintype_card]
        exact Nat.cast_le.mpr Fintype.one_lt_card
      · rw [ENat.card_eq_top_of_infinite]
        exact le_top
    rcases eq_or_lt_of_le h2 with hcard2 | hlt2
    · rw [mu_eq_one_of_card_two G hcard2.symm, one_mul, ← add_assoc]
      exact xind_union_le_of_card_eq_two hcard2.symm hcov
    · have h3 : (3 : ℕ∞) ≤ ENat.card G := by
        rcases eq_top_or_lt_top (ENat.card G) with htop | hfin
        · rw [htop]; exact le_top
        · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
          rw [← hk] at hlt2 ⊢
          exact Nat.cast_le.mpr (Nat.cast_lt.mp hlt2)
      rw [mu_eq_two_of_three_le_card G h3]
      exact xind_union_le_two_mul hcov

/-! ### Sharpness for arbitrary `(m, n)` with `n ≤ m` -/

private def sumLexBotIso {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P] [SMul G Q]
    [IsEmpty Q] : EquivariantOrderIso G (P ⊕ₗ Q) P where
  toOrderIso :=
    let e : (P ⊕ₗ Q) ≃ P :=
      { toFun := fun z ↦ match ofLex z with | Sum.inl p => p | Sum.inr q => isEmptyElim q
        invFun := Sum.inlₗ
        left_inv := fun z ↦ by
          rcases toLex.surjective z with ⟨p | q, rfl⟩
          · rfl
          · exact isEmptyElim q
        right_inv := fun _ ↦ rfl }
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        rcases toLex.surjective a with ⟨p₁ | q₁, rfl⟩
        · rcases toLex.surjective b with ⟨p₂ | q₂, rfl⟩
          · change p₁ ≤ p₂ ↔ Sum.inlₗ p₁ ≤ Sum.inlₗ p₂
            exact (Sum.Lex.inl_le_inl_iff (α := P) (β := Q)).symm
          · exact isEmptyElim q₂
        · exact isEmptyElim q₁ }
  map_smul' := fun g z ↦ by
    rcases toLex.surjective z with ⟨p | q, rfl⟩
    · rw [smul_inlₗ]; rfl
    · exact isEmptyElim q

/-- For any group `G` with `3 ≤ ENat.card G` and integers `n ≤ m`, there exists a free `G`-poset
`Q = Q₁ ⊔ Q₂` (finite when `G` is finite) such that `xind G Q₁ = m`, `xind G Q₂ = n`, and
`xind G Q = m + 2 * (n + 1)`. -/
theorem exists_union_sharp_of_three_le_card (G : Type u) [Group G] (hG : 3 ≤ ENat.card G)
    {m n : ℕ} (hnm : n ≤ m) :
    ∃ (Q : Type u) (_ : PartialOrder Q) (_ : MulAction G Q)
      (_ : CovariantClass G Q (· • ·) (· ≤ ·)) (Q₁ Q₂ : SubMulAction G Q),
      IsFreeAction G Q ∧ (Finite G → Finite Q) ∧ Q₁ ⊔ Q₂ = ⊤ ∧
        xind G Q₁ = (m : ℕ∞) ∧ xind G Q₂ = (n : ℕ∞) ∧
        xind G Q = ((m + 2 * (n + 1) : ℕ) : ℕ∞) := by
  obtain ⟨g, hg⟩ := exists_inj_fin_three hG
  have _ : Nontrivial G := ⟨⟨g 0, g 1, fun h ↦ by
    have : (0 : Fin 3) = 1 := hg h
    exact Fin.zero_ne_one this⟩⟩
  let P := UnionCounterexPoset G g
  let P₁ := unionCounterexP1 G g
  let P₂ := unionCounterexP2 G g
  let _ : Nonempty P₁ := ⟨⟨⟨1, 0⟩, Or.inl rfl⟩⟩
  let _ : Nonempty P₂ := ⟨⟨⟨1, 1⟩, Or.inl rfl⟩⟩
  let R := IteratedPosetJoin P n
  let R₁ := iteratedPosetJoinSubMulAction P₁ n
  let R₂ := iteratedPosetJoinSubMulAction P₂ n
  have hR_free : IsFreeAction G R :=
    isFreeAction_iteratedPosetJoin (isFreeAction_unionCounterexPoset G g) n
  have hR_cov : R₁ ⊔ R₂ = ⊤ :=
    iteratedPosetJoinSubMulAction_sup_eq_top (unionCounterexP1_sup_P2 G g) n
  have hR₁_xind : xind G R₁ = (n : ℕ∞) := by
    rw [xind_congr (iteratedPosetJoinSubMulActionIso P₁ n),
      xind_iteratedPosetJoin (G := G) (P := P₁) n, xind_unionCounterexP1]
    simp
  have hR₂_xind : xind G R₂ = (n : ℕ∞) := by
    rw [xind_congr (iteratedPosetJoinSubMulActionIso P₂ n),
      xind_iteratedPosetJoin (G := G) (P := P₂) n, xind_unionCounterexP2]
    simp
  have hR_xind : xind G R = ((3 * n + 2 : ℕ) : ℕ∞) := by
    rw [xind_iteratedPosetJoin (G := G) (P := P) n, xind_unionCounterexPoset hg]
    norm_cast; ring
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · refine ⟨R, inferInstance, inferInstance, inferInstance, R₁, R₂, hR_free,
      fun _ ↦ inferInstance, hR_cov, hR₁_xind, hR₂_xind, ?_⟩
    rw [hR_xind]; norm_cast; ring
  · let d : ℕ := m - n - 1
    let Q := R ⊕ₗ CrossTarget G d
    let Q₁ := sumLexSubMulAction R₁ (⊤ : SubMulAction G (CrossTarget G d))
    let Q₂ := sumLexSubMulAction R₂ (⊥ : SubMulAction G (CrossTarget G d))
    have hQ_free : IsFreeAction G Q := isFreeAction_sumLex hR_free (isFreeAction_crossTarget G d)
    have hQ_fin : Finite G → Finite Q := fun _ ↦
      Finite.of_equiv _ (toLex : R ⊕ CrossTarget G d ≃ R ⊕ₗ CrossTarget G d)
    have hQ_cov : Q₁ ⊔ Q₂ = ⊤ :=
      sumLexSubMulAction_sup_eq_top hR_cov (sup_bot_eq (⊤ : SubMulAction G (CrossTarget G d)))
    have hQ₁_xind : xind G Q₁ = (m : ℕ∞) := by
      let e : EquivariantOrderIso G Q₁ (R₁ ⊕ₗ CrossTarget G d) :=
        (sumLexSubMulActionIso R₁ (⊤ : SubMulAction G (CrossTarget G d))).trans
          (EquivariantOrderIso.sumLexCongr (EquivariantOrderIso.refl G R₁)
            (EquivariantOrderIso.subMulActionTop G (CrossTarget G d)))
      let _ : Nonempty R₁ :=
        ⟨(iteratedPosetJoinSubMulActionIso P₁ n).symm
          (Classical.arbitrary (IteratedPosetJoin P₁ n))⟩
      rw [xind_congr e, xind_sumLex, hR₁_xind, xind_crossTarget]
      norm_cast; omega
    have hQ₂_xind : xind G Q₂ = (n : ℕ∞) := by
      let _ : IsEmpty (⊥ : SubMulAction G (CrossTarget G d)) := ⟨fun x ↦ x.2⟩
      let e : EquivariantOrderIso G Q₂ R₂ :=
        (sumLexSubMulActionIso R₂ (⊥ : SubMulAction G (CrossTarget G d))).trans sumLexBotIso
      rw [xind_congr e, hR₂_xind]
    have hQ_xind : xind G Q = ((m + 2 * (n + 1) : ℕ) : ℕ∞) := by
      rw [xind_sumLex, hR_xind, xind_crossTarget]
      norm_cast; omega
    exact ⟨Q, inferInstance, inferInstance, inferInstance, Q₁, Q₂, hQ_free, hQ_fin, hQ_cov,
      hQ₁_xind, hQ₂_xind, hQ_xind⟩

/-! ### Topological and simplicial index gaps on `UnionCounterexPoset` -/

/-- For every discrete group `G` and injective `g : Fin 3 → G`,
`topInd G (orderComplex (UnionCounterexPoset G g)) = 1`. -/
theorem topInd_unionCounterexPoset (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {g : Fin 3 → G} (hg : Function.Injective g) :
    topInd G (orderComplex (UnionCounterexPoset G g)) = 1 := by
  have hle : topInd G (orderComplex (UnionCounterexPoset G g)) ≤ 1 := by
    have h := topInd_orderComplex_le_of_cover (G := G) (unionCounterexP1_sup_P2 G g)
    have h1 : topInd G (orderComplex (unionCounterexP1 G g)) = 0 :=
      (topInd_orderComplex_eq_zero_iff_xind_eq_zero G (unionCounterexP1 G g)).mpr
        (xind_unionCounterexP1 G g)
    have h2 : topInd G (orderComplex (unionCounterexP2 G g)) = 0 :=
      (topInd_orderComplex_eq_zero_iff_xind_eq_zero G (unionCounterexP2 G g)).mpr
        (xind_unionCounterexP2 G g)
    simpa [h1, h2] using h
  have hne : topInd G (orderComplex (UnionCounterexPoset G g)) ≠ 0 := fun h0 ↦ by
    have hx0 := (topInd_orderComplex_eq_zero_iff_xind_eq_zero G (UnionCounterexPoset G g)).mp h0
    rw [xind_unionCounterexPoset hg] at hx0
    exact (by decide : (2 : ℕ∞) ≠ 0) hx0
  exact le_antisymm hle (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne))

/-- For any group `G` and injective `g : Fin 3 → G`,
`sind G (orderComplex (UnionCounterexPoset G g)) = 1`. -/
theorem sind_unionCounterexPoset (G : Type u) [Group G] {g : Fin 3 → G}
    (hg : Function.Injective g) :
    sind G (orderComplex (UnionCounterexPoset G g)) = 1 := by
  have hle : sind G (orderComplex (UnionCounterexPoset G g)) ≤ 1 := by
    have h := sind_orderComplex_le_of_cover (G := G) (unionCounterexP1_sup_P2 G g)
    have h1 : sind G (orderComplex (unionCounterexP1 G g)) = 0 :=
      (sind_orderComplex_eq_zero_iff_xind_eq_zero G (unionCounterexP1 G g)).mpr
        (xind_unionCounterexP1 G g)
    have h2 : sind G (orderComplex (unionCounterexP2 G g)) = 0 :=
      (sind_orderComplex_eq_zero_iff_xind_eq_zero G (unionCounterexP2 G g)).mpr
        (xind_unionCounterexP2 G g)
    simpa [h1, h2] using h
  have hne : sind G (orderComplex (UnionCounterexPoset G g)) ≠ 0 := fun h0 ↦ by
    have hx0 := (sind_orderComplex_eq_zero_iff_xind_eq_zero G (UnionCounterexPoset G g)).mp h0
    rw [xind_unionCounterexPoset hg] at hx0
    exact (by decide : (2 : ℕ∞) ≠ 0) hx0
  exact le_antisymm hle (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne))

/-- For `1 ≤ n` and injective `g : Fin 3 → G`, the `n`-fold join
`Q = IteratedPosetJoin (UnionCounterexPoset G g) (n - 1)` satisfies `xind G Q = 3 * n - 1` and
`sind G (orderComplex Q) ≤ 2 * n - 1`. -/
theorem xind_and_sind_iteratedJoin_unionCounterexPoset (G : Type u) [Group G] {g : Fin 3 → G}
    (hg : Function.Injective g) {n : ℕ} (hn : 1 ≤ n) :
    xind G (IteratedPosetJoin (UnionCounterexPoset G g) (n - 1)) = ((3 * n - 1 : ℕ) : ℕ∞) ∧
      sind G (orderComplex (IteratedPosetJoin (UnionCounterexPoset G g) (n - 1))) ≤
        ((2 * n - 1 : ℕ) : ℕ∞) := by
  have _ : Nontrivial G := ⟨⟨g 0, g 1, fun h ↦ Fin.zero_ne_one (hg h)⟩⟩
  refine ⟨?_, ?_⟩
  · rw [xind_iteratedPosetJoin (G := G) (P := UnionCounterexPoset G g) (n - 1),
      xind_unionCounterexPoset hg]
    norm_cast; omega
  · have h := sind_orderComplex_iteratedPosetJoin_le (G := G) (P := UnionCounterexPoset G g) (n - 1)
    rw [sind_unionCounterexPoset G hg] at h
    refine h.trans_eq ?_
    norm_cast; omega

/-- For any group `G` with `3 ≤ ENat.card G` and any `k : ℕ`, there exists a free `G`-poset `Q`
(finite when `G` is finite) with finite indices `xind G Q = x`, `sind G (orderComplex Q) = s`,
`s + k ≤ x`, and `3 * s ≤ 2 * x`. -/
theorem exists_poset_xind_minus_sind_ge (G : Type u) [Group G] (hG : 3 ≤ ENat.card G) (k : ℕ) :
    ∃ (Q : Type u) (_ : PartialOrder Q) (_ : MulAction G Q)
      (_ : CovariantClass G Q (· • ·) (· ≤ ·)),
      IsFreeAction G Q ∧ (Finite G → Finite Q) ∧
        ∃ (x s : ℕ), xind G Q = (x : ℕ∞) ∧ sind G (orderComplex Q) = (s : ℕ∞) ∧
          s + k ≤ x ∧ 3 * s ≤ 2 * x := by
  obtain ⟨g, hg⟩ := exists_inj_fin_three hG
  let Q := IteratedPosetJoin (UnionCounterexPoset G g) k
  have hQ_free : IsFreeAction G Q :=
    isFreeAction_iteratedPosetJoin (isFreeAction_unionCounterexPoset G g) k
  obtain ⟨hx_eq, hs_le⟩ :=
    xind_and_sind_iteratedJoin_unionCounterexPoset G hg (Nat.le_add_left 1 k)
  have hs_le' : sind G (orderComplex Q) ≤ ((2 * k + 1 : ℕ) : ℕ∞) := by
    simpa [Q, show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using hs_le
  have hs_lt : sind G (orderComplex Q) < ⊤ :=
    hs_le'.trans_lt (ENat.natCast_lt_top _)
  obtain ⟨s, hs_eq⟩ := WithTop.ne_top_iff_exists.mp hs_lt.ne
  have hs_nat : s ≤ 2 * k + 1 := by
    rw [← hs_eq] at hs_le'
    exact Nat.cast_le.mp hs_le'
  refine ⟨Q, inferInstance, inferInstance, inferInstance, hQ_free, fun _ ↦ inferInstance,
    3 * k + 2, s, ?_, hs_eq.symm, by omega, by omega⟩
  simpa [Q, show 3 * (k + 1) - 1 = 3 * k + 2 by omega] using hx_eq

end Papers.arxiv_2605_12909
