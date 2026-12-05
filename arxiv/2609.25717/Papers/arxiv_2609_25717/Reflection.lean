module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ding, Lingen Ding, "A common
   interleaver for two antichain polynomials on $[k]$$\times$ $P_{n,s}$", arXiv:2609.25717,
   https://arxiv.org/abs/2609.25717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25717.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

/-!
# Reflection Enumeration for Noncrossing Quadruples

Formalization of Lemma `lem:reflection` in Section 2 of Jian Ding and Lingen Ding, *"A common
interleaver for two antichain polynomials on `[k] × P_{n,s}`"* (`arXiv:2609.25717`), enumerating
noncrossing quadruples `(X, Y, U, V)` of strictly increasing sequences in `[a], [b], [c], [d]`
via the explicit Krattenthaler–Sulanke mixed-turn reflection bijection.

## Main declarations

- `IncSeq`: strictly increasing sequence of length `r` in `Chain m = {1, ..., m}`.
- `card_incSeq`: cardinality `Fintype.card (IncSeq m r) = m.choose r`.
- `IsCrossingQuad`: crossing condition `∃ h l, (U l).1 ≤ (X h).1 ∧ (Y h).1 ≤ (V l).1`.
- `card_crossing_quadruples`, `card_noncrossing_quadruples`,
  `card_noncrossing_quadruples_cast`: enumeration of crossing and noncrossing quadruples via
  extended binomial coefficients `chooseZ`.

## Source correspondence

- In `arXiv:2609.25717`
  (`A-common-interleaver-for-two-antichain-polynomials-on-__k_____P__n,s_.tex`):
  - Section 2 (`\label{lem:reflection}`, `\eqref{eq:crossing}`, `\eqref{eq:reflection-count}`):
    `IncSeq`, `IsCrossingQuad`, `card_crossing_quadruples`, `card_noncrossing_quadruples`,
    `card_noncrossing_quadruples_cast`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25717

/-! ### Strictly Increasing Sequences in Finite Chains -/

/-- A strictly increasing sequence `x_1 < ⋯ < x_r` of elements in `Chain m = {1, ..., m}`. -/
@[ext] structure IncSeq (m r : ℕ) : Type where
  /-- The underlying sequence `Fin r → Chain m`. -/
  toFun : Fin r → Chain m
  /-- Strict monotonicity of the sequence. -/
  strictMono' : StrictMono toFun
  deriving DecidableEq

/-- Coercion from `IncSeq m r` to functions `Fin r → Chain m`. -/
instance instCoeFunIncSeq (m r : ℕ) : CoeFun (IncSeq m r) (fun _ ↦ Fin r → Chain m) where
  coe := IncSeq.toFun

/-- Every `IncSeq m r` is strictly monotone. -/
theorem IncSeq.strictMono {m r : ℕ} (X : IncSeq m r) : StrictMono X :=
  X.strictMono'

/-- Every `IncSeq m r` is monotone. -/
theorem IncSeq.monotone {m r : ℕ} (X : IncSeq m r) : Monotone X :=
  X.strictMono.monotone

/-- Equivalence between `IncSeq m r` and the subtype `{f : Fin r → Chain m // StrictMono f}`. -/
def incSeqSubtypeEquiv (m r : ℕ) :
    IncSeq m r ≃ {f : Fin r → Chain m // StrictMono f} where
  toFun X := ⟨X.toFun, X.strictMono'⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `incSeqSubtypeEquiv`. -/
@[simp] lemma incSeqSubtypeEquiv_apply (m r : ℕ) (X : IncSeq m r) :
    (incSeqSubtypeEquiv m r X).1 = X := rfl

/-- Evaluation of `incSeqSubtypeEquiv.symm`. -/
@[simp] lemma incSeqSubtypeEquiv_symm_apply (m r : ℕ)
    (f : {f : Fin r → Chain m // StrictMono f}) :
    (incSeqSubtypeEquiv m r).symm f = ⟨f.1, f.2⟩ := rfl

/-- Finite type instance on `IncSeq m r` transferred from `{f : Fin r → Chain m // StrictMono f}`.
-/
noncomputable instance instFintypeIncSeq (m r : ℕ) : Fintype (IncSeq m r) :=
  Fintype.ofEquiv _ (incSeqSubtypeEquiv m r).symm

/-- Equivalence between `IncSeq m r` and `r`-element subsets of `Chain m`. -/
noncomputable def incSeqEquivPowersetCard (m r : ℕ) :
    IncSeq m r ≃ Finset.powersetCard r (Finset.univ : Finset (Chain m)) where
  toFun X :=
    ⟨Finset.univ.image X,
      Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,
          by rw [Finset.card_image_of_injective _ X.strictMono.injective, Finset.card_fin]⟩⟩
  invFun s :=
    let emb := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
    ⟨emb, emb.strictMono⟩
  left_inv X := by
    apply IncSeq.ext
    funext i
    have hcard : (Finset.univ.image X).card = r := by
      rw [Finset.card_image_of_injective _ X.strictMono.injective, Finset.card_fin]
    have huniq := Finset.orderEmbOfFin_unique hcard
      (fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)) X.strictMono
    exact congrArg (fun g : Fin r → Chain m ↦ g i) huniq.symm
  right_inv s := by
    ext x
    have hcard : s.1.card = r := (Finset.mem_powersetCard.mp s.2).2
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem s.1 hcard i
    · intro hx
      have hrange : Set.range (s.1.orderEmbOfFin hcard) = (s.1 : Set (Chain m)) :=
        Finset.range_orderEmbOfFin s.1 hcard
      have hx' : x ∈ Set.range (s.1.orderEmbOfFin hcard) := by
        rw [hrange]
        exact hx
      rcases hx' with ⟨i, hi⟩
      exact ⟨i, hi⟩

/-- Cardinality of `IncSeq m r` equals `m.choose r`. -/
theorem card_incSeq (m r : ℕ) : Fintype.card (IncSeq m r) = m.choose r := by
  rw [Fintype.card_congr (incSeqEquivPowersetCard m r), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, card_chain]

private def mkIncSeqNat {m r : ℕ} (g : Fin r → ℕ) (h1 : ∀ x, 1 ≤ g x) (hm : ∀ x, g x ≤ m)
    (hstrict : StrictMono g) : IncSeq m r where
  toFun x := chainMk (g x) (h1 x) (hm x)
  strictMono' _ _ hxy := hstrict hxy

private lemma incSeq_pos {m r : ℕ} (X : IncSeq m r) (x : Fin r) : 1 ≤ (X x).1 :=
  chain_one_le (X x)

private lemma incSeq_le {m r : ℕ} (X : IncSeq m r) (x : Fin r) : (X x).1 ≤ m :=
  chain_le (X x)

private lemma incSeq_strictMono_val {m r : ℕ} (X : IncSeq m r) {x y : Fin r} (hxy : x < y) :
    (X x).1 < (X y).1 :=
  X.strictMono hxy

private lemma incSeq_monotone_val {m r : ℕ} (X : IncSeq m r) {x y : Fin r} (hxy : x ≤ y) :
    (X x).1 ≤ (X y).1 :=
  X.monotone hxy

/-! ### Crossing Predicate and Reflection Bijection -/

/-- Crossing condition for a quadruple `(X, Y, U, V)` of strictly increasing sequences: there exist
indices `h` and `l` such that `x_h ≥ u_l` and `y_h ≤ v_l`. -/
def IsCrossingQuad {a b c d i j : ℕ}
    (X : IncSeq a i) (Y : IncSeq b i) (U : IncSeq c j) (V : IncSeq d j) : Prop :=
  ∃ (h : Fin i) (l : Fin j), (U l).1 ≤ (X h).1 ∧ (Y h).1 ≤ (V l).1

/-- Definitional unfolding of `IsCrossingQuad`. -/
lemma isCrossingQuad_def {a b c d i j : ℕ}
    (X : IncSeq a i) (Y : IncSeq b i) (U : IncSeq c j) (V : IncSeq d j) :
    IsCrossingQuad X Y U V =
      ∃ (h : Fin i) (l : Fin j), (U l).1 ≤ (X h).1 ∧ (Y h).1 ≤ (V l).1 := rfl

/-- Characterization of `IsCrossingQuad`. -/
@[simp, grind =] lemma isCrossingQuad_iff {a b c d i j : ℕ}
    (X : IncSeq a i) (Y : IncSeq b i) (U : IncSeq c j) (V : IncSeq d j) :
    IsCrossingQuad X Y U V ↔
      ∃ (h : Fin i) (l : Fin j), (U l).1 ≤ (X h).1 ∧ (Y h).1 ≤ (V l).1 := Iff.rfl

/-- Decidability of the crossing predicate `IsCrossingQuad` over finite index ranges. -/
instance instDecidableIsCrossingQuad {a b c d i j : ℕ}
    (X : IncSeq a i) (Y : IncSeq b i) (U : IncSeq c j) (V : IncSeq d j) :
    Decidable (IsCrossingQuad X Y U V) :=
  inferInstanceAs
    (Decidable (∃ (h : Fin i) (l : Fin j), (U l).1 ≤ (X h).1 ∧ (Y h).1 ≤ (V l).1))

private abbrev Quad (a b c d i j : ℕ) : Type :=
  IncSeq a i × IncSeq b i × IncSeq c j × IncSeq d j

private abbrev ReflQuad (a b c d i j : ℕ) : Type :=
  IncSeq (a + 1) (i + 1) × IncSeq (b - 1) (i - 1) ×
    IncSeq (c - 1) (j - 1) × IncSeq (d + 1) (j + 1)

private def threePieceFun {r : ℕ} (f g : Fin (r - 1) → ℕ) (K C : ℕ) (hK : K ≤ r - 1)
    (m : Fin r) : ℕ :=
  have := m.isLt
  if _ : m.1 < K then C - f ⟨K - 1 - m.1, by omega⟩
  else if _ : m.1 = K then C
  else g ⟨m.1 - 1, by omega⟩ + 1

private lemma threePieceFun_lt {r : ℕ} {f g : Fin (r - 1) → ℕ} {K C : ℕ} {hK : K ≤ r - 1}
    {m : Fin r} (hm : m.1 < K) :
    threePieceFun f g K C hK m = C - f ⟨K - 1 - m.1, by omega⟩ := by
  simp [threePieceFun, hm]

private lemma threePieceFun_eq {r : ℕ} {f g : Fin (r - 1) → ℕ} {K C : ℕ} {hK : K ≤ r - 1}
    {m : Fin r} (hm : m.1 = K) :
    threePieceFun f g K C hK m = C := by
  simp [threePieceFun, hm]

private lemma threePieceFun_gt {r : ℕ} {f g : Fin (r - 1) → ℕ} {K C : ℕ} {hK : K ≤ r - 1}
    {m : Fin r} (hm : K < m.1) :
    threePieceFun f g K C hK m = g ⟨m.1 - 1, by omega⟩ + 1 := by
  have h1 : ¬ m.1 < K := by omega
  have h2 : m.1 ≠ K := by omega
  simp [threePieceFun, h1, h2]

private lemma threePieceFun_strictMono {r K C : ℕ} (f g : Fin (r - 1) → ℕ) (hK_le : K ≤ r - 1)
    (hf1 : ∀ x, 1 ≤ f x) (hfC : ∀ x, x.1 < K → f x < C)
    (hf_strict : StrictMono f) (hg_strict : StrictMono g)
    (hC_le : ∀ (hK : K < r - 1), C ≤ g ⟨K, hK⟩) :
    StrictMono (threePieceFun f g K C hK_le) := by
  intro x y hxy
  have hx_lt := x.isLt
  have hy_lt := y.isLt
  have hxy' : x.1 < y.1 := hxy
  by_cases hx : x.1 < K <;> by_cases hy : y.1 < K
  · rw [threePieceFun_lt hx, threePieceFun_lt hy]
    have hlt_idx : (⟨K - 1 - y.1, by omega⟩ : Fin (r - 1)) < ⟨K - 1 - x.1, by omega⟩ := by
      change K - 1 - y.1 < K - 1 - x.1; omega
    have hflt := hf_strict hlt_idx
    have hfC' := hfC ⟨K - 1 - x.1, by omega⟩ (by change K - 1 - x.1 < K; omega)
    omega
  · rw [threePieceFun_lt hx]
    by_cases hyEq : y.1 = K
    · rw [threePieceFun_eq hyEq]
      have hpos := hf1 ⟨K - 1 - x.1, by omega⟩
      have hfC' := hfC ⟨K - 1 - x.1, by omega⟩ (by change K - 1 - x.1 < K; omega)
      omega
    · have hyGt : K < y.1 := by omega
      rw [threePieceFun_gt hyGt]
      have hK_lt : K < r - 1 := by omega
      have hle_g : g ⟨K, hK_lt⟩ ≤ g ⟨y.1 - 1, by omega⟩ :=
        hg_strict.monotone (show (⟨K, hK_lt⟩ : Fin (r - 1)) ≤ ⟨y.1 - 1, by omega⟩ by
          change K ≤ y.1 - 1; omega)
      have hC' := hC_le hK_lt
      omega
  · exfalso; omega
  · by_cases hxEq : x.1 = K
    · have hyGt : K < y.1 := by omega
      rw [threePieceFun_eq hxEq, threePieceFun_gt hyGt]
      have hK_lt : K < r - 1 := by omega
      have hle_g : g ⟨K, hK_lt⟩ ≤ g ⟨y.1 - 1, by omega⟩ :=
        hg_strict.monotone (show (⟨K, hK_lt⟩ : Fin (r - 1)) ≤ ⟨y.1 - 1, by omega⟩ by
          change K ≤ y.1 - 1; omega)
      have hC' := hC_le hK_lt
      omega
    · have hxGt : K < x.1 := by omega
      have hyGt : K < y.1 := by omega
      rw [threePieceFun_gt hxGt, threePieceFun_gt hyGt]
      have hlt_g : (⟨x.1 - 1, by omega⟩ : Fin (r - 1)) < ⟨y.1 - 1, by omega⟩ := by
        change x.1 - 1 < y.1 - 1; omega
      have hg' := hg_strict hlt_g
      omega

private def twoPieceFun {r : ℕ} (f : Fin (r + 1) → ℕ) (K C : ℕ) (hK : K < r + 1)
    (m : Fin r) : ℕ :=
  have := m.isLt
  if _ : m.1 < K then C - f ⟨K - 1 - m.1, by omega⟩
  else f ⟨m.1 + 1, by omega⟩ - 1

private lemma twoPieceFun_lt {r : ℕ} {f : Fin (r + 1) → ℕ} {K C : ℕ} {hK : K < r + 1}
    {m : Fin r} (hm : m.1 < K) :
    twoPieceFun f K C hK m = C - f ⟨K - 1 - m.1, by omega⟩ := by
  simp [twoPieceFun, hm]

private lemma twoPieceFun_ge {r : ℕ} {f : Fin (r + 1) → ℕ} {K C : ℕ} {hK : K < r + 1}
    {m : Fin r} (hm : K ≤ m.1) :
    twoPieceFun f K C hK m = f ⟨m.1 + 1, by omega⟩ - 1 := by
  have h1 : ¬ m.1 < K := by omega
  simp [twoPieceFun, h1]

private lemma twoPieceFun_strictMono {r K C : ℕ} (f : Fin (r + 1) → ℕ) (hK_lt : K < r + 1)
    (hf1 : ∀ x, 1 ≤ f x) (hf_lt : ∀ x, x.1 < K → f x < C)
    (hf_gt : ∀ x, K < x.1 → C < f x) (hf_strict : StrictMono f) :
    StrictMono (twoPieceFun f K C hK_lt) := by
  intro x y hxy
  have hx_lt := x.isLt
  have hy_lt := y.isLt
  have hxy' : x.1 < y.1 := hxy
  by_cases hx : x.1 < K <;> by_cases hy : y.1 < K
  · rw [twoPieceFun_lt hx, twoPieceFun_lt hy]
    have hlt_idx : (⟨K - 1 - y.1, by omega⟩ : Fin (r + 1)) < ⟨K - 1 - x.1, by omega⟩ := by
      change K - 1 - y.1 < K - 1 - x.1; omega
    have hflt := hf_strict hlt_idx
    have hfC := hf_lt ⟨K - 1 - x.1, by omega⟩ (by change K - 1 - x.1 < K; omega)
    omega
  · have hy_ge : K ≤ y.1 := Nat.le_of_not_lt hy
    rw [twoPieceFun_lt hx, twoPieceFun_ge hy_ge]
    have hpos := hf1 ⟨K - 1 - x.1, by omega⟩
    have hfC := hf_lt ⟨K - 1 - x.1, by omega⟩ (by change K - 1 - x.1 < K; omega)
    have hgt := hf_gt ⟨y.1 + 1, by omega⟩ (by change K < y.1 + 1; omega)
    omega
  · exfalso; omega
  · have hx_ge : K ≤ x.1 := Nat.le_of_not_lt hx
    have hy_ge : K ≤ y.1 := Nat.le_of_not_lt hy
    rw [twoPieceFun_ge hx_ge, twoPieceFun_ge hy_ge]
    have hlt_idx : (⟨x.1 + 1, by omega⟩ : Fin (r + 1)) < ⟨y.1 + 1, by omega⟩ := by
      change x.1 + 1 < y.1 + 1; omega
    have hflt := hf_strict hlt_idx
    have h1 := hf1 ⟨x.1 + 1, by omega⟩
    omega

private lemma min_fin_fst_eq {i j : ℕ} (P : Fin i → Fin j → Prop)
    [DecidablePred fun h : Fin i ↦ ∃ l : Fin j, P h l]
    (hne : (Finset.univ.filter fun h : Fin i ↦ ∃ l : Fin j, P h l).Nonempty)
    {I₀ : Fin i} (hmem : ∃ l, P I₀ l) (hmin : ∀ h l, P h l → I₀ ≤ h) :
    (Finset.univ.filter fun h : Fin i ↦ ∃ l : Fin j, P h l).min' hne = I₀ := by
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le _ I₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
  · refine Finset.le_min' _ _ _ fun h hh ↦ ?_
    obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hh).2
    exact hmin h l hl

private lemma min_fin_snd_eq {i j : ℕ} (P : Fin i → Fin j → Prop)
    [DecidablePred fun l : Fin j ↦ ∃ h : Fin i, P h l]
    (hne : (Finset.univ.filter fun l : Fin j ↦ ∃ h : Fin i, P h l).Nonempty)
    {J₀ : Fin j} (hmem : ∃ h, P h J₀) (hmin : ∀ h l, P h l → J₀ ≤ l) :
    (Finset.univ.filter fun l : Fin j ↦ ∃ h : Fin i, P h l).min' hne = J₀ := by
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le _ J₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
  · refine Finset.le_min' _ _ _ fun l hl ↦ ?_
    obtain ⟨h, hh⟩ := (Finset.mem_filter.mp hl).2
    exact hmin h l hh

private def gammaP {a b c d i j : ℕ} (q : Quad a b c d i j) (h : Fin i) (l : Fin j) : Prop :=
  (q.2.2.1 l).1 ≤ (q.1 h).1 ∧ (q.2.1 h).1 ≤ (q.2.2.2 l).1

private instance instDecidableGammaP {a b c d i j : ℕ} (q : Quad a b c d i j)
    (h : Fin i) (l : Fin j) : Decidable (gammaP q h l) :=
  inferInstanceAs (Decidable ((q.2.2.1 l).1 ≤ (q.1 h).1 ∧ (q.2.1 h).1 ≤ (q.2.2.2 l).1))

private lemma gamma_hne1 {a b c d i j : ℕ} (q : Quad a b c d i j)
    (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) :
    (Finset.univ.filter fun h : Fin i ↦ ∃ l : Fin j, gammaP q h l).Nonempty := by
  obtain ⟨h, l, hl⟩ := hq
  exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl⟩⟩

private lemma gamma_hne2 {a b c d i j : ℕ} (q : Quad a b c d i j)
    (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) :
    (Finset.univ.filter fun l : Fin j ↦ ∃ h : Fin i, gammaP q h l).Nonempty := by
  obtain ⟨h, l, hl⟩ := hq
  exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hl⟩⟩

private def gammaI {a b c d i j : ℕ} (q : Quad a b c d i j)
    (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) : Fin i :=
  (Finset.univ.filter fun h : Fin i ↦ ∃ l : Fin j, gammaP q h l).min' (gamma_hne1 q hq)

private def gammaJ {a b c d i j : ℕ} (q : Quad a b c d i j)
    (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) : Fin j :=
  (Finset.univ.filter fun l : Fin j ↦ ∃ h : Fin i, gammaP q h l).min' (gamma_hne2 q hq)

private lemma gamma_spec {a b c d i j : ℕ} (q : Quad a b c d i j)
    (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) :
    gammaP q (gammaI q hq) (gammaJ q hq) ∧
      (∀ h l, gammaP q h l → gammaI q hq ≤ h ∧ gammaJ q hq ≤ l) ∧
      (∀ h : Fin i, h < gammaI q hq → (q.1 h).1 < (q.2.2.1 (gammaJ q hq)).1) ∧
      (∀ l : Fin j, l < gammaJ q hq → (q.2.2.2 l).1 < (q.2.1 (gammaI q hq)).1) := by
  let I := gammaI q hq
  let J := gammaJ q hq
  obtain ⟨l₀, hl₀⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ (gamma_hne1 q hq))).2
  obtain ⟨h₀, hh₀⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ (gamma_hne2 q hq))).2
  have hJ_le : J ≤ l₀ :=
    Finset.min'_le _ l₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, I, hl₀⟩)
  have hI_le : I ≤ h₀ :=
    Finset.min'_le _ h₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, J, hh₀⟩)
  have hPIJ : gammaP q I J := by
    have hU : (q.2.2.1 J).1 ≤ (q.2.2.1 l₀).1 := incSeq_monotone_val q.2.2.1 hJ_le
    have hY : (q.2.1 I).1 ≤ (q.2.1 h₀).1 := incSeq_monotone_val q.2.1 hI_le
    exact ⟨hU.trans hl₀.1, hY.trans hh₀.2⟩
  refine ⟨hPIJ, fun h l hl ↦ ?_, fun h hh ↦ ?_, fun l hl ↦ ?_⟩
  · exact ⟨Finset.min'_le _ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl⟩),
      Finset.min'_le _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hl⟩)⟩
  · by_contra hnot
    have hUX : (q.2.2.1 J).1 ≤ (q.1 h).1 := Nat.le_of_not_lt hnot
    have hYV : (q.2.1 h).1 ≤ (q.2.2.2 J).1 :=
      (le_of_lt (incSeq_strictMono_val q.2.1 hh)).trans hPIJ.2
    have hle : I ≤ h :=
      Finset.min'_le _ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, J, hUX, hYV⟩)
    exact not_lt_of_ge hle hh
  · by_contra hnot
    have hVY : (q.2.1 I).1 ≤ (q.2.2.2 l).1 := Nat.le_of_not_lt hnot
    have hUX : (q.2.2.1 l).1 ≤ (q.1 I).1 :=
      (le_of_lt (incSeq_strictMono_val q.2.2.1 hl)).trans hPIJ.1
    have hle : J ≤ l :=
      Finset.min'_le _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, I, hUX, hVY⟩)
    exact not_lt_of_ge hle hl

private lemma gamma_eq_iff {a b c d i j : ℕ} (q : Quad a b c d i j)
    (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) {I₀ : Fin i} {J₀ : Fin j}
    (hmem : gammaP q I₀ J₀) (hmin : ∀ h l, gammaP q h l → I₀ ≤ h ∧ J₀ ≤ l) :
    gammaI q hq = I₀ ∧ gammaJ q hq = J₀ :=
  ⟨min_fin_fst_eq (gammaP q) (gamma_hne1 q hq) ⟨J₀, hmem⟩ (fun h l hl ↦ (hmin h l hl).1),
   min_fin_snd_eq (gammaP q) (gamma_hne2 q hq) ⟨I₀, hmem⟩ (fun h l hl ↦ (hmin h l hl).2)⟩

private def gammaMap {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (q : Quad a b c d i j) (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) :
    ReflQuad a b c d i j :=
  let X := q.1; let Y := q.2.1; let U := q.2.2.1; let V := q.2.2.2
  let I := gammaI q hq; let J := gammaJ q hq
  let α := (U J).1; let β := (Y I).1
  let hspec := gamma_spec q hq
  let hI_lt : I.1 < i := I.isLt
  let hJ_lt : J.1 < j := J.isLt
  let X' : IncSeq (a + 1) (i + 1) :=
    mkIncSeqNat
      (threePieceFun (r := i + 1) (fun x ↦ (X x).1) (fun x ↦ (X x).1) I.1 α hI_lt.le)
      (fun m ↦ by
        rcases lt_trichotomy m.1 I.1 with hm | hm | hm
        · rw [threePieceFun_lt hm]
          exact Nat.sub_pos_of_lt (hspec.2.2.1 _ (Fin.lt_def.mpr (by dsimp only; omega)))
        · rw [threePieceFun_eq hm]; exact incSeq_pos U J
        · rw [threePieceFun_gt hm]
          have := incSeq_pos X ⟨m.1 - 1, by have := m.isLt; omega⟩; omega)
      (fun m ↦ by
        rcases lt_trichotomy m.1 I.1 with hm | hm | hm
        · rw [threePieceFun_lt hm]
          dsimp only [α, U, J]
          have h1 := incSeq_pos X ⟨I.1 - 1 - m.1, by omega⟩
          have h2 := hspec.1.1.trans (incSeq_le X I); omega
        · rw [threePieceFun_eq hm]; exact (hspec.1.1.trans (incSeq_le X I)).trans (by omega)
        · rw [threePieceFun_gt hm]
          have := incSeq_le X ⟨m.1 - 1, by have := m.isLt; omega⟩; omega)
      (threePieceFun_strictMono (r := i + 1) (fun x ↦ (X x).1) (fun x ↦ (X x).1) hI_lt.le
        (fun x ↦ incSeq_pos X x)
        (fun x hx ↦ hspec.2.2.1 x hx)
        (fun _ _ hxy ↦ incSeq_strictMono_val X hxy)
        (fun _ _ hxy ↦ incSeq_strictMono_val X hxy)
        (fun _ ↦ hspec.1.1))
  let Y' : IncSeq (b - 1) (i - 1) :=
    mkIncSeqNat
      (twoPieceFun (r := i - 1) (fun x ↦ (Y ⟨x.1, by omega⟩).1) I.1 β (by omega))
      (fun m ↦ by
        rcases lt_or_ge m.1 I.1 with hm | hm
        · rw [twoPieceFun_lt hm]; dsimp only
          exact Nat.sub_pos_of_lt (incSeq_strictMono_val Y (Fin.lt_def.mpr (by dsimp only; omega)))
        · rw [twoPieceFun_ge hm]; dsimp only
          exact Nat.sub_pos_of_lt (lt_of_le_of_lt (incSeq_pos Y I)
            (incSeq_strictMono_val Y (Fin.lt_def.mpr (by dsimp only; omega)))))
      (fun m ↦ by
        rcases lt_or_ge m.1 I.1 with hm | hm
        · rw [twoPieceFun_lt hm]; dsimp only
          have h1 := incSeq_pos Y ⟨I.1 - 1 - m.1, by omega⟩
          have h2 := incSeq_le Y I; omega
        · rw [twoPieceFun_ge hm]; dsimp only
          exact Nat.sub_le_sub_right (incSeq_le Y _) 1)
      (twoPieceFun_strictMono (r := i - 1) (fun x ↦ (Y ⟨x.1, by omega⟩).1) (by omega)
        (fun x ↦ incSeq_pos Y _)
        (fun x hx ↦ incSeq_strictMono_val Y (Fin.lt_def.mpr (by dsimp only; exact hx)))
        (fun x hx ↦ incSeq_strictMono_val Y (Fin.lt_def.mpr (by dsimp only; exact hx)))
        (fun _ _ hxy ↦ incSeq_strictMono_val Y (Fin.mk_lt_mk.mpr hxy)))
  let U' : IncSeq (c - 1) (j - 1) :=
    mkIncSeqNat
      (twoPieceFun (r := j - 1) (fun x ↦ (U ⟨x.1, by omega⟩).1) J.1 α (by omega))
      (fun m ↦ by
        rcases lt_or_ge m.1 J.1 with hm | hm
        · rw [twoPieceFun_lt hm]; dsimp only
          exact Nat.sub_pos_of_lt (incSeq_strictMono_val U (Fin.lt_def.mpr (by dsimp only; omega)))
        · rw [twoPieceFun_ge hm]; dsimp only
          exact Nat.sub_pos_of_lt (lt_of_le_of_lt (incSeq_pos U J)
            (incSeq_strictMono_val U (Fin.lt_def.mpr (by dsimp only; omega)))))
      (fun m ↦ by
        rcases lt_or_ge m.1 J.1 with hm | hm
        · rw [twoPieceFun_lt hm]; dsimp only
          have h1 := incSeq_pos U ⟨J.1 - 1 - m.1, by omega⟩
          have h2 := incSeq_le U J; omega
        · rw [twoPieceFun_ge hm]; dsimp only
          exact Nat.sub_le_sub_right (incSeq_le U _) 1)
      (twoPieceFun_strictMono (r := j - 1) (fun x ↦ (U ⟨x.1, by omega⟩).1) (by omega)
        (fun x ↦ incSeq_pos U _)
        (fun x hx ↦ incSeq_strictMono_val U (Fin.lt_def.mpr (by dsimp only; exact hx)))
        (fun x hx ↦ incSeq_strictMono_val U (Fin.lt_def.mpr (by dsimp only; exact hx)))
        (fun _ _ hxy ↦ incSeq_strictMono_val U (Fin.mk_lt_mk.mpr hxy)))
  let V' : IncSeq (d + 1) (j + 1) :=
    mkIncSeqNat
      (threePieceFun (r := j + 1) (fun x ↦ (V x).1) (fun x ↦ (V x).1) J.1 β hJ_lt.le)
      (fun m ↦ by
        rcases lt_trichotomy m.1 J.1 with hm | hm | hm
        · rw [threePieceFun_lt hm]
          exact Nat.sub_pos_of_lt (hspec.2.2.2 _ (Fin.lt_def.mpr (by dsimp only; omega)))
        · rw [threePieceFun_eq hm]; exact incSeq_pos Y I
        · rw [threePieceFun_gt hm]
          have := incSeq_pos V ⟨m.1 - 1, by have := m.isLt; omega⟩; omega)
      (fun m ↦ by
        rcases lt_trichotomy m.1 J.1 with hm | hm | hm
        · rw [threePieceFun_lt hm]
          dsimp only [β, Y, I]
          have h1 := incSeq_pos V ⟨J.1 - 1 - m.1, by omega⟩
          have h2 := hspec.1.2.trans (incSeq_le V J); omega
        · rw [threePieceFun_eq hm]; exact (hspec.1.2.trans (incSeq_le V J)).trans (by omega)
        · rw [threePieceFun_gt hm]
          have := incSeq_le V ⟨m.1 - 1, by have := m.isLt; omega⟩; omega)
      (threePieceFun_strictMono (r := j + 1) (fun x ↦ (V x).1) (fun x ↦ (V x).1) hJ_lt.le
        (fun x ↦ incSeq_pos V x)
        (fun x hx ↦ hspec.2.2.2 x hx)
        (fun _ _ hxy ↦ incSeq_strictMono_val V hxy)
        (fun _ _ hxy ↦ incSeq_strictMono_val V hxy)
        (fun _ ↦ hspec.1.2))
  ⟨X', Y', U', V'⟩

private lemma gammaMap_X_lt {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (q : Quad a b c d i j) (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2)
    {m : Fin (i + 1)} (hm : m.1 < (gammaI q hq).1) :
    ((gammaMap hi hj q hq).1 m).1 =
      (q.2.2.1 (gammaJ q hq)).1 - (q.1 ⟨(gammaI q hq).1 - 1 - m.1, by omega⟩).1 := by
  dsimp only [gammaMap, mkIncSeqNat, chainMk_val]
  exact threePieceFun_lt hm

private lemma gammaMap_X_eq {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (q : Quad a b c d i j) (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2)
    {m : Fin (i + 1)} (hm : m.1 = (gammaI q hq).1) :
    ((gammaMap hi hj q hq).1 m).1 = (q.2.2.1 (gammaJ q hq)).1 := by
  dsimp only [gammaMap, mkIncSeqNat, chainMk_val]
  exact threePieceFun_eq hm

private lemma gammaMap_X_gt {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (q : Quad a b c d i j) (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2)
    {m : Fin (i + 1)} (hm : (gammaI q hq).1 < m.1) :
    ((gammaMap hi hj q hq).1 m).1 = (q.1 ⟨m.1 - 1, by omega⟩).1 + 1 := by
  dsimp only [gammaMap, mkIncSeqNat, chainMk_val]
  exact threePieceFun_gt hm

private lemma gammaMap_Y_lt {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (q : Quad a b c d i j) (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2)
    {m : Fin (i - 1)} (hm : m.1 < (gammaI q hq).1) :
    ((gammaMap hi hj q hq).2.1 m).1 =
      (q.2.1 (gammaI q hq)).1 - (q.2.1 ⟨(gammaI q hq).1 - 1 - m.1, by omega⟩).1 := by
  dsimp only [gammaMap, mkIncSeqNat, chainMk_val]
  exact twoPieceFun_lt hm

private lemma gammaMap_Y_ge {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (q : Quad a b c d i j) (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2)
    {m : Fin (i - 1)} (hm : (gammaI q hq).1 ≤ m.1) :
    ((gammaMap hi hj q hq).2.1 m).1 = (q.2.1 ⟨m.1 + 1, by omega⟩).1 - 1 := by
  dsimp only [gammaMap, mkIncSeqNat, chainMk_val]
  exact twoPieceFun_ge hm

private lemma gammaMap_U_lt {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (q : Quad a b c d i j) (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2)
    {m : Fin (j - 1)} (hm : m.1 < (gammaJ q hq).1) :
    ((gammaMap hi hj q hq).2.2.1 m).1 =
      (q.2.2.1 (gammaJ q hq)).1 - (q.2.2.1 ⟨(gammaJ q hq).1 - 1 - m.1, by omega⟩).1 := by
  dsimp only [gammaMap, mkIncSeqNat, chainMk_val]
  exact twoPieceFun_lt hm

private lemma gammaMap_U_ge {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (q : Quad a b c d i j) (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2)
    {m : Fin (j - 1)} (hm : (gammaJ q hq).1 ≤ m.1) :
    ((gammaMap hi hj q hq).2.2.1 m).1 = (q.2.2.1 ⟨m.1 + 1, by omega⟩).1 - 1 := by
  dsimp only [gammaMap, mkIncSeqNat, chainMk_val]
  exact twoPieceFun_ge hm

private lemma gammaMap_V_lt {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (q : Quad a b c d i j) (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2)
    {m : Fin (j + 1)} (hm : m.1 < (gammaJ q hq).1) :
    ((gammaMap hi hj q hq).2.2.2 m).1 =
      (q.2.1 (gammaI q hq)).1 - (q.2.2.2 ⟨(gammaJ q hq).1 - 1 - m.1, by omega⟩).1 := by
  dsimp only [gammaMap, mkIncSeqNat, chainMk_val]
  exact threePieceFun_lt hm

private lemma gammaMap_V_eq {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (q : Quad a b c d i j) (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2)
    {m : Fin (j + 1)} (hm : m.1 = (gammaJ q hq).1) :
    ((gammaMap hi hj q hq).2.2.2 m).1 = (q.2.1 (gammaI q hq)).1 := by
  dsimp only [gammaMap, mkIncSeqNat, chainMk_val]
  exact threePieceFun_eq hm

private lemma gammaMap_V_gt {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (q : Quad a b c d i j) (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2)
    {m : Fin (j + 1)} (hm : (gammaJ q hq).1 < m.1) :
    ((gammaMap hi hj q hq).2.2.2 m).1 = (q.2.2.2 ⟨m.1 - 1, by omega⟩).1 + 1 := by
  dsimp only [gammaMap, mkIncSeqNat, chainMk_val]
  exact threePieceFun_gt hm

private def auxTail {m r : ℕ} (F : IncSeq (m - 1) (r - 1)) (h : Fin r) : ℕ :=
  if hx : h.1 < r - 1 then (F ⟨h.1, hx⟩).1 else m

private lemma auxTail_strictMono {m r : ℕ} (hm : 1 ≤ m) (F : IncSeq (m - 1) (r - 1)) :
    StrictMono (auxTail F) := by
  intro x y hxy
  dsimp only [auxTail]
  split_ifs with hx hy hy
  · exact incSeq_strictMono_val F hxy
  · have := incSeq_le F ⟨x.1, hx⟩; omega
  · exfalso; have : x.1 < y.1 := hxy; omega
  · exfalso; have : x.1 < y.1 := hxy; omega

private lemma auxTail_pos {m r : ℕ} (hm : 1 ≤ m) (F : IncSeq (m - 1) (r - 1)) (h : Fin r) :
    1 ≤ auxTail F h := by
  dsimp only [auxTail]
  split_ifs with hx
  · exact incSeq_pos F ⟨h.1, hx⟩
  · exact hm

private lemma auxTail_le {m r : ℕ} (F : IncSeq (m - 1) (r - 1)) (h : Fin r) :
    auxTail F h ≤ m := by
  dsimp only [auxTail]
  split_ifs with hx
  · have := incSeq_le F ⟨h.1, hx⟩; omega
  · exact le_rfl

private def deltaP {a b c d i j : ℕ} (q' : ReflQuad a b c d i j) (h : Fin i) (l : Fin j) : Prop :=
  (q'.1 ⟨h.1, Nat.lt_succ_of_lt h.2⟩).1 ≤ auxTail q'.2.2.1 l ∧
    (q'.2.2.2 ⟨l.1, Nat.lt_succ_of_lt l.2⟩).1 ≤ auxTail q'.2.1 h

private instance instDecidableDeltaP {a b c d i j : ℕ} (q' : ReflQuad a b c d i j)
    (h : Fin i) (l : Fin j) : Decidable (deltaP q' h l) :=
  inferInstanceAs
    (Decidable ((q'.1 ⟨h.1, Nat.lt_succ_of_lt h.2⟩).1 ≤ auxTail q'.2.2.1 l ∧
      (q'.2.2.2 ⟨l.1, Nat.lt_succ_of_lt l.2⟩).1 ≤ auxTail q'.2.1 h))

private lemma delta_last_mem {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j) :
    deltaP q' ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ := by
  dsimp only [deltaP, auxTail]
  have hnot1 : ¬ j - 1 < j - 1 := Nat.lt_irrefl _
  have hnot2 : ¬ i - 1 < i - 1 := Nat.lt_irrefl _
  simp only [hnot1, hnot2, ↓reduceDIte]
  have hX_last : (q'.1 ⟨i - 1, by omega⟩).1 + 1 ≤ (q'.1 ⟨i, by omega⟩).1 :=
    incSeq_strictMono_val q'.1 (show (⟨i - 1, by omega⟩ : Fin (i + 1)) < ⟨i, by omega⟩ by
      change i - 1 < i; omega)
  have hX_le := incSeq_le q'.1 ⟨i, by omega⟩
  have hV_last : (q'.2.2.2 ⟨j - 1, by omega⟩).1 + 1 ≤ (q'.2.2.2 ⟨j, by omega⟩).1 :=
    incSeq_strictMono_val q'.2.2.2 (show (⟨j - 1, by omega⟩ : Fin (j + 1)) < ⟨j, by omega⟩ by
      change j - 1 < j; omega)
  have hV_le := incSeq_le q'.2.2.2 ⟨j, by omega⟩
  omega

private lemma delta_hne1 {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j) :
    (Finset.univ.filter fun h : Fin i ↦ ∃ l : Fin j, deltaP q' h l).Nonempty :=
  ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨j - 1, by omega⟩, delta_last_mem hi hj hac hdb q'⟩⟩

private lemma delta_hne2 {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j) :
    (Finset.univ.filter fun l : Fin j ↦ ∃ h : Fin i, deltaP q' h l).Nonempty :=
  ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨i - 1, by omega⟩, delta_last_mem hi hj hac hdb q'⟩⟩

private def deltaI {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j) : Fin i :=
  (Finset.univ.filter fun h : Fin i ↦ ∃ l : Fin j, deltaP q' h l).min'
    (delta_hne1 hi hj hac hdb q')

private def deltaJ {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j) : Fin j :=
  (Finset.univ.filter fun l : Fin j ↦ ∃ h : Fin i, deltaP q' h l).min'
    (delta_hne2 hi hj hac hdb q')

private lemma delta_spec {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j) :
    let I' := deltaI hi hj hac hdb q'
    let J' := deltaJ hi hj hac hdb q'
    deltaP q' I' J' ∧
      (∀ h l, deltaP q' h l → I' ≤ h ∧ J' ≤ l) ∧
      (∀ h : Fin i, h < I' → auxTail q'.2.1 h < (q'.2.2.2 ⟨J'.1, Nat.lt_succ_of_lt J'.2⟩).1) ∧
      (∀ l : Fin j, l < J' → auxTail q'.2.2.1 l < (q'.1 ⟨I'.1, Nat.lt_succ_of_lt I'.2⟩).1) := by
  let I' := deltaI hi hj hac hdb q'
  let J' := deltaJ hi hj hac hdb q'
  obtain ⟨l₀, hl₀⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ (delta_hne1 hi hj hac hdb q'))).2
  obtain ⟨h₀, hh₀⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ (delta_hne2 hi hj hac hdb q'))).2
  have hJ_le : J' ≤ l₀ :=
    Finset.min'_le _ l₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, I', hl₀⟩)
  have hI_le : I' ≤ h₀ :=
    Finset.min'_le _ h₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, J', hh₀⟩)
  have hPIJ : deltaP q' I' J' := by
    have hX : (q'.1 ⟨I'.1, Nat.lt_succ_of_lt I'.2⟩).1 ≤
        (q'.1 ⟨h₀.1, Nat.lt_succ_of_lt h₀.2⟩).1 :=
      incSeq_monotone_val q'.1 (Fin.mk_le_mk.mpr hI_le)
    have hV : (q'.2.2.2 ⟨J'.1, Nat.lt_succ_of_lt J'.2⟩).1 ≤
        (q'.2.2.2 ⟨l₀.1, Nat.lt_succ_of_lt l₀.2⟩).1 :=
      incSeq_monotone_val q'.2.2.2 (Fin.mk_le_mk.mpr hJ_le)
    exact ⟨hX.trans hh₀.1, hV.trans hl₀.2⟩
  refine ⟨hPIJ, fun h l hl ↦ ?_, fun h hh ↦ ?_, fun l hl ↦ ?_⟩
  · exact ⟨Finset.min'_le _ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl⟩),
      Finset.min'_le _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hl⟩)⟩
  · by_contra hnot
    have hVY : (q'.2.2.2 ⟨J'.1, Nat.lt_succ_of_lt J'.2⟩).1 ≤ auxTail q'.2.1 h :=
      Nat.le_of_not_lt hnot
    have hXU : (q'.1 ⟨h.1, Nat.lt_succ_of_lt h.2⟩).1 ≤ auxTail q'.2.2.1 J' :=
      (le_of_lt (incSeq_strictMono_val q'.1 (show (⟨h.1, Nat.lt_succ_of_lt h.2⟩ : Fin (i + 1)) <
        ⟨I'.1, Nat.lt_succ_of_lt I'.2⟩ from hh))).trans hPIJ.1
    have hle : I' ≤ h :=
      Finset.min'_le _ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, J', hXU, hVY⟩)
    exact not_lt_of_ge hle hh
  · by_contra hnot
    have hUX : (q'.1 ⟨I'.1, Nat.lt_succ_of_lt I'.2⟩).1 ≤ auxTail q'.2.2.1 l :=
      Nat.le_of_not_lt hnot
    have hVY : (q'.2.2.2 ⟨l.1, Nat.lt_succ_of_lt l.2⟩).1 ≤ auxTail q'.2.1 I' :=
      (le_of_lt (incSeq_strictMono_val q'.2.2.2
        (show (⟨l.1, Nat.lt_succ_of_lt l.2⟩ : Fin (j + 1)) <
          ⟨J'.1, Nat.lt_succ_of_lt J'.2⟩ from hl))).trans hPIJ.2
    have hle : J' ≤ l :=
      Finset.min'_le _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, I', hUX, hVY⟩)
    exact not_lt_of_ge hle hl

private lemma delta_eq_iff {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j) {I₀ : Fin i} {J₀ : Fin j}
    (hmem : deltaP q' I₀ J₀) (hmin : ∀ h l, deltaP q' h l → I₀ ≤ h ∧ J₀ ≤ l) :
    deltaI hi hj hac hdb q' = I₀ ∧ deltaJ hi hj hac hdb q' = J₀ :=
  ⟨min_fin_fst_eq (deltaP q') (delta_hne1 hi hj hac hdb q') ⟨J₀, hmem⟩
      (fun h l hl ↦ (hmin h l hl).1),
   min_fin_snd_eq (deltaP q') (delta_hne2 hi hj hac hdb q') ⟨I₀, hmem⟩
      (fun h l hl ↦ (hmin h l hl).2)⟩

private def deltaMap {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b)
    (q' : ReflQuad a b c d i j) :
    Quad a b c d i j :=
  let X' := q'.1; let Y' := q'.2.1; let U' := q'.2.2.1; let V' := q'.2.2.2
  let I' := deltaI hi hj hac hdb q'
  let J' := deltaJ hi hj hac hdb q'
  let α' := (X' ⟨I'.1, Nat.lt_succ_of_lt I'.2⟩).1
  let β' := (V' ⟨J'.1, Nat.lt_succ_of_lt J'.2⟩).1
  let hspec := delta_spec hi hj hac hdb q'
  let hI'_lt : I'.1 < i := I'.isLt
  let hJ'_lt : J'.1 < j := J'.isLt
  have hα'_le_a : α' ≤ a := by
    have hlt := incSeq_strictMono_val X'
      (show (⟨I'.1, Nat.lt_succ_of_lt I'.2⟩ : Fin (i + 1)) < ⟨i, Nat.lt_succ_self i⟩ from I'.2)
    have hle := incSeq_le X' ⟨i, Nat.lt_succ_self i⟩; omega
  have hβ'_le_d : β' ≤ d := by
    have hlt := incSeq_strictMono_val V'
      (show (⟨J'.1, Nat.lt_succ_of_lt J'.2⟩ : Fin (j + 1)) < ⟨j, Nat.lt_succ_self j⟩ from J'.2)
    have hle := incSeq_le V' ⟨j, Nat.lt_succ_self j⟩; omega
  let X : IncSeq a i :=
    mkIncSeqNat (twoPieceFun (r := i) (fun x ↦ (X' x).1) I'.1 α' (Nat.lt_succ_of_lt I'.2))
      (fun m ↦ by
        rcases lt_or_ge m.1 I'.1 with hm | hm
        · rw [twoPieceFun_lt hm]
          exact Nat.sub_pos_of_lt (incSeq_strictMono_val X' (Fin.lt_def.mpr (by dsimp only; omega)))
        · rw [twoPieceFun_ge hm]
          exact Nat.sub_pos_of_lt
            (lt_of_le_of_lt (incSeq_pos X' ⟨I'.1, Nat.lt_succ_of_lt I'.2⟩)
              (incSeq_strictMono_val X' (Fin.lt_def.mpr (by dsimp only; omega)))))
      (fun m ↦ by
        rcases lt_or_ge m.1 I'.1 with hm | hm
        · rw [twoPieceFun_lt hm]
          have hpos := incSeq_pos X' ⟨I'.1 - 1 - m.1, by omega⟩; omega
        · rw [twoPieceFun_ge hm]
          have hle := incSeq_le X' ⟨m.1 + 1, by have := m.isLt; omega⟩; omega)
      (twoPieceFun_strictMono (r := i) (fun x ↦ (X' x).1) (Nat.lt_succ_of_lt I'.2)
        (fun x ↦ incSeq_pos X' x)
        (fun x hx ↦ incSeq_strictMono_val X' (show x < ⟨I'.1, Nat.lt_succ_of_lt I'.2⟩ from hx))
        (fun x hx ↦ incSeq_strictMono_val X' (show ⟨I'.1, Nat.lt_succ_of_lt I'.2⟩ < x from hx))
        (fun _ _ hxy ↦ incSeq_strictMono_val X' hxy))
  let Y : IncSeq b i :=
    mkIncSeqNat
      (threePieceFun (r := i) (fun x ↦ (Y' x).1) (fun x ↦ (Y' x).1) I'.1 β' (by omega))
      (fun m ↦ by
        rcases lt_trichotomy m.1 I'.1 with hm | hm | hm
        · rw [threePieceFun_lt hm]
          have hm_lt : I'.1 - 1 - m.1 < i - 1 := by omega
          have haux : (Y' ⟨I'.1 - 1 - m.1, hm_lt⟩).1 < β' := by
            simpa [auxTail, hm_lt] using
              hspec.2.2.1 ⟨I'.1 - 1 - m.1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
          exact Nat.sub_pos_of_lt haux
        · rw [threePieceFun_eq hm]; exact incSeq_pos V' ⟨J'.1, Nat.lt_succ_of_lt J'.2⟩
        · rw [threePieceFun_gt hm]
          have := incSeq_pos Y' ⟨m.1 - 1, by have := m.isLt; omega⟩; omega)
      (fun m ↦ by
        rcases lt_trichotomy m.1 I'.1 with hm | hm | hm
        · rw [threePieceFun_lt hm]
          have hpos := incSeq_pos Y' ⟨I'.1 - 1 - m.1, by omega⟩; omega
        · rw [threePieceFun_eq hm]; exact hβ'_le_d.trans hdb
        · rw [threePieceFun_gt hm]
          exact Nat.add_le_of_le_sub hb (incSeq_le Y' ⟨m.1 - 1, by have := m.isLt; omega⟩))
      (threePieceFun_strictMono (r := i) (fun x ↦ (Y' x).1) (fun x ↦ (Y' x).1) (by omega)
        (fun x ↦ incSeq_pos Y' x)
        (fun x hx ↦ by
          have hx_lt : x.1 < i - 1 := by omega
          simpa [auxTail, hx_lt] using hspec.2.2.1 ⟨x.1, by omega⟩ hx)
        (fun _ _ hxy ↦ incSeq_strictMono_val Y' hxy)
        (fun _ _ hxy ↦ incSeq_strictMono_val Y' hxy)
        (fun hK ↦ by
          have h := hspec.1.2
          dsimp only [I', J', Y', V', β', auxTail] at h ⊢
          have hK' : (deltaI hi hj hac hdb q').1 < i - 1 := hK
          simpa only [hK', ↓reduceDIte] using h))
  let U : IncSeq c j :=
    mkIncSeqNat
      (threePieceFun (r := j) (fun x ↦ (U' x).1) (fun x ↦ (U' x).1) J'.1 α' (by omega))
      (fun m ↦ by
        rcases lt_trichotomy m.1 J'.1 with hm | hm | hm
        · rw [threePieceFun_lt hm]
          have hm_lt : J'.1 - 1 - m.1 < j - 1 := by omega
          have haux : (U' ⟨J'.1 - 1 - m.1, hm_lt⟩).1 < α' := by
            simpa [auxTail, hm_lt] using
              hspec.2.2.2 ⟨J'.1 - 1 - m.1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
          exact Nat.sub_pos_of_lt haux
        · rw [threePieceFun_eq hm]; exact incSeq_pos X' ⟨I'.1, Nat.lt_succ_of_lt I'.2⟩
        · rw [threePieceFun_gt hm]
          have := incSeq_pos U' ⟨m.1 - 1, by have := m.isLt; omega⟩; omega)
      (fun m ↦ by
        rcases lt_trichotomy m.1 J'.1 with hm | hm | hm
        · rw [threePieceFun_lt hm]
          have hpos := incSeq_pos U' ⟨J'.1 - 1 - m.1, by omega⟩; omega
        · rw [threePieceFun_eq hm]; exact hα'_le_a.trans hac
        · rw [threePieceFun_gt hm]
          exact Nat.add_le_of_le_sub hc (incSeq_le U' ⟨m.1 - 1, by have := m.isLt; omega⟩))
      (threePieceFun_strictMono (r := j) (fun x ↦ (U' x).1) (fun x ↦ (U' x).1) (by omega)
        (fun x ↦ incSeq_pos U' x)
        (fun x hx ↦ by
          have hx_lt : x.1 < j - 1 := by omega
          simpa [auxTail, hx_lt] using hspec.2.2.2 ⟨x.1, by omega⟩ hx)
        (fun _ _ hxy ↦ incSeq_strictMono_val U' hxy)
        (fun _ _ hxy ↦ incSeq_strictMono_val U' hxy)
        (fun hK ↦ by
          have h := hspec.1.1
          dsimp only [I', J', U', X', α', auxTail] at h ⊢
          have hK' : (deltaJ hi hj hac hdb q').1 < j - 1 := hK
          simpa only [hK', ↓reduceDIte] using h))
  let V : IncSeq d j :=
    mkIncSeqNat (twoPieceFun (r := j) (fun x ↦ (V' x).1) J'.1 β' (Nat.lt_succ_of_lt J'.2))
      (fun m ↦ by
        rcases lt_or_ge m.1 J'.1 with hm | hm
        · rw [twoPieceFun_lt hm]
          exact Nat.sub_pos_of_lt (incSeq_strictMono_val V' (Fin.lt_def.mpr (by dsimp only; omega)))
        · rw [twoPieceFun_ge hm]
          exact Nat.sub_pos_of_lt
            (lt_of_le_of_lt (incSeq_pos V' ⟨J'.1, Nat.lt_succ_of_lt J'.2⟩)
              (incSeq_strictMono_val V' (Fin.lt_def.mpr (by dsimp only; omega)))))
      (fun m ↦ by
        rcases lt_or_ge m.1 J'.1 with hm | hm
        · rw [twoPieceFun_lt hm]
          have hpos := incSeq_pos V' ⟨J'.1 - 1 - m.1, by omega⟩; omega
        · rw [twoPieceFun_ge hm]
          have hle := incSeq_le V' ⟨m.1 + 1, by have := m.isLt; omega⟩; omega)
      (twoPieceFun_strictMono (r := j) (fun x ↦ (V' x).1) (Nat.lt_succ_of_lt J'.2)
        (fun x ↦ incSeq_pos V' x)
        (fun x hx ↦ incSeq_strictMono_val V' (show x < ⟨J'.1, Nat.lt_succ_of_lt J'.2⟩ from hx))
        (fun x hx ↦ incSeq_strictMono_val V' (show ⟨J'.1, Nat.lt_succ_of_lt J'.2⟩ < x from hx))
        (fun _ _ hxy ↦ incSeq_strictMono_val V' hxy))
  ⟨X, Y, U, V⟩

private lemma deltaMap_X_lt {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j)
    {m : Fin i} (hm : m.1 < (deltaI hi hj hac hdb q').1) :
    ((deltaMap hi hj hb hc hac hdb q').1 m).1 =
      (q'.1 ⟨(deltaI hi hj hac hdb q').1, Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩).1 -
        (q'.1 ⟨(deltaI hi hj hac hdb q').1 - 1 - m.1, by omega⟩).1 := by
  dsimp only [deltaMap, mkIncSeqNat, chainMk_val]
  exact twoPieceFun_lt hm

private lemma deltaMap_X_ge {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j)
    {m : Fin i} (hm : (deltaI hi hj hac hdb q').1 ≤ m.1) :
    ((deltaMap hi hj hb hc hac hdb q').1 m).1 = (q'.1 ⟨m.1 + 1, by omega⟩).1 - 1 := by
  dsimp only [deltaMap, mkIncSeqNat, chainMk_val]
  exact twoPieceFun_ge hm

private lemma deltaMap_Y_lt {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j)
    {m : Fin i} (hm : m.1 < (deltaI hi hj hac hdb q').1) :
    ((deltaMap hi hj hb hc hac hdb q').2.1 m).1 =
      (q'.2.2.2 ⟨(deltaJ hi hj hac hdb q').1, Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩).1 -
        (q'.2.1 ⟨(deltaI hi hj hac hdb q').1 - 1 - m.1,
          by have := (deltaI hi hj hac hdb q').isLt; omega⟩).1 := by
  dsimp only [deltaMap, mkIncSeqNat, chainMk_val]
  exact threePieceFun_lt hm

private lemma deltaMap_Y_eq {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j)
    {m : Fin i} (hm : m.1 = (deltaI hi hj hac hdb q').1) :
    ((deltaMap hi hj hb hc hac hdb q').2.1 m).1 =
      (q'.2.2.2 ⟨(deltaJ hi hj hac hdb q').1,
        Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩).1 := by
  dsimp only [deltaMap, mkIncSeqNat, chainMk_val]
  exact threePieceFun_eq hm

private lemma deltaMap_Y_gt {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j)
    {m : Fin i} (hm : (deltaI hi hj hac hdb q').1 < m.1) :
    ((deltaMap hi hj hb hc hac hdb q').2.1 m).1 =
      (q'.2.1 ⟨m.1 - 1, by have := m.isLt; omega⟩).1 + 1 := by
  dsimp only [deltaMap, mkIncSeqNat, chainMk_val]
  exact threePieceFun_gt hm

private lemma deltaMap_U_lt {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j)
    {m : Fin j} (hm : m.1 < (deltaJ hi hj hac hdb q').1) :
    ((deltaMap hi hj hb hc hac hdb q').2.2.1 m).1 =
      (q'.1 ⟨(deltaI hi hj hac hdb q').1, Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩).1 -
        (q'.2.2.1 ⟨(deltaJ hi hj hac hdb q').1 - 1 - m.1,
          by have := (deltaJ hi hj hac hdb q').isLt; omega⟩).1 := by
  dsimp only [deltaMap, mkIncSeqNat, chainMk_val]
  exact threePieceFun_lt hm

private lemma deltaMap_U_eq {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j)
    {m : Fin j} (hm : m.1 = (deltaJ hi hj hac hdb q').1) :
    ((deltaMap hi hj hb hc hac hdb q').2.2.1 m).1 =
      (q'.1 ⟨(deltaI hi hj hac hdb q').1, Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩).1 := by
  dsimp only [deltaMap, mkIncSeqNat, chainMk_val]
  exact threePieceFun_eq hm

private lemma deltaMap_U_gt {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j)
    {m : Fin j} (hm : (deltaJ hi hj hac hdb q').1 < m.1) :
    ((deltaMap hi hj hb hc hac hdb q').2.2.1 m).1 =
      (q'.2.2.1 ⟨m.1 - 1, by have := m.isLt; omega⟩).1 + 1 := by
  dsimp only [deltaMap, mkIncSeqNat, chainMk_val]
  exact threePieceFun_gt hm

private lemma deltaMap_V_lt {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j)
    {m : Fin j} (hm : m.1 < (deltaJ hi hj hac hdb q').1) :
    ((deltaMap hi hj hb hc hac hdb q').2.2.2 m).1 =
      (q'.2.2.2 ⟨(deltaJ hi hj hac hdb q').1, Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩).1 -
        (q'.2.2.2 ⟨(deltaJ hi hj hac hdb q').1 - 1 - m.1, by omega⟩).1 := by
  dsimp only [deltaMap, mkIncSeqNat, chainMk_val]
  exact twoPieceFun_lt hm

private lemma deltaMap_V_ge {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j)
    {m : Fin j} (hm : (deltaJ hi hj hac hdb q').1 ≤ m.1) :
    ((deltaMap hi hj hb hc hac hdb q').2.2.2 m).1 = (q'.2.2.2 ⟨m.1 + 1, by omega⟩).1 - 1 := by
  dsimp only [deltaMap, mkIncSeqNat, chainMk_val]
  exact twoPieceFun_ge hm

private lemma isCrossingQuad_deltaMap {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) (q' : ReflQuad a b c d i j) :
    let q := deltaMap hi hj hb hc hac hdb q'
    IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  refine ⟨deltaI hi hj hac hdb q', deltaJ hi hj hac hdb q', ?_, ?_⟩
  · rw [deltaMap_U_eq hi hj hb hc hac hdb q' rfl, deltaMap_X_ge hi hj hb hc hac hdb q' le_rfl]
    have hlt := incSeq_strictMono_val q'.1
      (show (⟨(deltaI hi hj hac hdb q').1,
        Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩ : Fin (i + 1)) <
        ⟨(deltaI hi hj hac hdb q').1 + 1, by omega⟩ from Nat.lt_succ_self _)
    omega
  · rw [deltaMap_Y_eq hi hj hb hc hac hdb q' rfl, deltaMap_V_ge hi hj hb hc hac hdb q' le_rfl]
    have hlt := incSeq_strictMono_val q'.2.2.2
      (show (⟨(deltaJ hi hj hac hdb q').1,
        Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩ : Fin (j + 1)) <
        ⟨(deltaJ hi hj hac hdb q').1 + 1, by omega⟩ from Nat.lt_succ_self _)
    omega

private lemma deltaMap_gammaMap {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b)
    (q : Quad a b c d i j) (hq : IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) :
    deltaMap hi hj hb hc hac hdb (gammaMap hi hj q hq) = q := by
  let I := gammaI q hq; let J := gammaJ q hq
  let q' := gammaMap hi hj q hq
  have hspec := gamma_spec q hq
  have hY'_aux_lt : ∀ m : Fin i, m.1 < I.1 →
      auxTail q'.2.1 m = (q.2.1 I).1 - (q.2.1 ⟨I.1 - 1 - m.1, by omega⟩).1 := fun m hm ↦ by
    have hm_sub : m.1 < i - 1 := by omega
    simp only [auxTail, hm_sub, ↓reduceDIte]
    exact gammaMap_Y_lt hi hj q hq hm
  have hY'_aux_ge : ∀ m : Fin i, I.1 ≤ m.1 → (q.2.1 I).1 ≤ auxTail q'.2.1 m := fun m hm ↦ by
    dsimp only [auxTail]
    split_ifs with hm_sub
    · rw [gammaMap_Y_ge hi hj q hq hm]; dsimp only
      have hlt := incSeq_strictMono_val q.2.1 (show I < ⟨m.1 + 1, by omega⟩ from
        by change I.1 < m.1 + 1; omega)
      dsimp only [I] at hlt ⊢
      omega
    · exact incSeq_le q.2.1 I
  have hU'_aux_lt : ∀ m : Fin j, m.1 < J.1 →
      auxTail q'.2.2.1 m = (q.2.2.1 J).1 - (q.2.2.1 ⟨J.1 - 1 - m.1, by omega⟩).1 :=
    fun m hm ↦ by
      have hm_sub : m.1 < j - 1 := by omega
      simp only [auxTail, hm_sub, ↓reduceDIte]
      exact gammaMap_U_lt hi hj q hq hm
  have hU'_aux_ge : ∀ m : Fin j, J.1 ≤ m.1 → (q.2.2.1 J).1 ≤ auxTail q'.2.2.1 m :=
    fun m hm ↦ by
      dsimp only [auxTail]
      split_ifs with hm_sub
      · rw [gammaMap_U_ge hi hj q hq hm]; dsimp only
        have hlt := incSeq_strictMono_val q.2.2.1 (show J < ⟨m.1 + 1, by omega⟩ from
          by change J.1 < m.1 + 1; omega)
        dsimp only [J] at hlt ⊢
        omega
      · exact incSeq_le q.2.2.1 J
  have hX_I : (q'.1 ⟨I.1, Nat.lt_succ_of_lt I.2⟩).1 = (q.2.2.1 J).1 :=
    gammaMap_X_eq hi hj q hq
      (rfl : (⟨I.1, Nat.lt_succ_of_lt I.2⟩ : Fin (i + 1)).1 = (gammaI q hq).1)
  have hV_J : (q'.2.2.2 ⟨J.1, Nat.lt_succ_of_lt J.2⟩).1 = (q.2.1 I).1 :=
    gammaMap_V_eq hi hj q hq
      (rfl : (⟨J.1, Nat.lt_succ_of_lt J.2⟩ : Fin (j + 1)).1 = (gammaJ q hq).1)
  have hP'IJ : deltaP q' I J :=
    ⟨by rw [hX_I]; exact hU'_aux_ge J le_rfl,
     by rw [hV_J]; exact hY'_aux_ge I le_rfl⟩
  have hP'_min : ∀ h l, deltaP q' h l → I ≤ h ∧ J ≤ l := fun h l hl ↦ by
    rcases hl with ⟨hXU, hVY⟩
    by_cases hh : h.1 < I.1 <;> by_cases hl' : l.1 < J.1
    · rw [gammaMap_X_lt hi hj q hq hh, hU'_aux_lt l hl'] at hXU
      rw [gammaMap_V_lt hi hj q hq hl', hY'_aux_lt h hh] at hVY
      dsimp only [I, J] at hXU hVY
      have h1 := hspec.2.2.1 ⟨(gammaI q hq).1 - 1 - h.1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; omega))
      have h2 := hspec.2.2.2 ⟨(gammaJ q hq).1 - 1 - l.1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; omega))
      have hP_back : gammaP q ⟨(gammaI q hq).1 - 1 - h.1, by omega⟩
          ⟨(gammaJ q hq).1 - 1 - l.1, by omega⟩ := by
        refine ⟨?_, ?_⟩
        · omega
        · omega
      have hcontra := (hspec.2.1 _ _ hP_back).1
      change (gammaI q hq).1 ≤ (gammaI q hq).1 - 1 - h.1 at hcontra; omega
    · have hleJ : J.1 ≤ l.1 := Nat.le_of_not_lt hl'
      have hV_ge : (q.2.1 I).1 ≤ (q'.2.2.2 ⟨l.1, Nat.lt_succ_of_lt l.2⟩).1 := by
        rw [← hV_J]
        exact incSeq_monotone_val q'.2.2.2 (show (⟨J.1, Nat.lt_succ_of_lt J.2⟩ : Fin (j + 1)) ≤
          ⟨l.1, Nat.lt_succ_of_lt l.2⟩ from hleJ)
      rw [hY'_aux_lt h hh] at hVY
      have hpos := incSeq_pos q.2.1 ⟨(gammaI q hq).1 - 1 - h.1, by omega⟩
      have hI_pos := incSeq_pos q.2.1 (gammaI q hq)
      dsimp only [I, J] at hVY hV_ge ⊢
      omega
    · have hleI : I.1 ≤ h.1 := Nat.le_of_not_lt hh
      have hX_ge : (q.2.2.1 J).1 ≤ (q'.1 ⟨h.1, Nat.lt_succ_of_lt h.2⟩).1 := by
        rw [← hX_I]
        exact incSeq_monotone_val q'.1 (show (⟨I.1, Nat.lt_succ_of_lt I.2⟩ : Fin (i + 1)) ≤
          ⟨h.1, Nat.lt_succ_of_lt h.2⟩ from hleI)
      rw [hU'_aux_lt l hl'] at hXU
      have hpos := incSeq_pos q.2.2.1 ⟨(gammaJ q hq).1 - 1 - l.1, by omega⟩
      have hJ_pos := incSeq_pos q.2.2.1 (gammaJ q hq)
      dsimp only [I, J] at hXU hX_ge ⊢
      omega
    · exact ⟨Nat.le_of_not_lt hh, Nat.le_of_not_lt hl'⟩
  obtain ⟨hI'_eq, hJ'_eq⟩ := delta_eq_iff hi hj hac hdb q' hP'IJ hP'_min
  have hI'_val : (deltaI hi hj hac hdb q').1 = (gammaI q hq).1 := congrArg Fin.val hI'_eq
  have hJ'_val : (deltaJ hi hj hac hdb q').1 = (gammaJ q hq).1 := congrArg Fin.val hJ'_eq
  have hα_eq : (q'.1 ⟨(deltaI hi hj hac hdb q').1,
      Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩).1 = (q.2.2.1 (gammaJ q hq)).1 := by
    have hmk : (⟨(deltaI hi hj hac hdb q').1,
        Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩ : Fin (i + 1)) =
        ⟨(gammaI q hq).1, Nat.lt_succ_of_lt (gammaI q hq).2⟩ := Fin.ext hI'_val
    rw [hmk]; exact hX_I
  have hβ_eq : (q'.2.2.2 ⟨(deltaJ hi hj hac hdb q').1,
      Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩).1 = (q.2.1 (gammaI q hq)).1 := by
    have hmk : (⟨(deltaJ hi hj hac hdb q').1,
        Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩ : Fin (j + 1)) =
        ⟨(gammaJ q hq).1, Nat.lt_succ_of_lt (gammaJ q hq).2⟩ := Fin.ext hJ'_val
    rw [hmk]; exact hV_J
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · ext m
    rcases lt_or_ge m.1 (gammaI q hq).1 with hm | hm
    · rw [deltaMap_X_lt hi hj hb hc hac hdb q' (by omega), hα_eq]
      have hmk : (⟨(deltaI hi hj hac hdb q').1 - 1 - m.1, by omega⟩ : Fin (i + 1)) =
          ⟨(gammaI q hq).1 - 1 - m.1, by omega⟩ := Fin.ext (by simp [hI'_val])
      rw [hmk, gammaMap_X_lt hi hj q hq (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨(gammaI q hq).1 - 1 - ((gammaI q hq).1 - 1 - m.1), by omega⟩ : Fin i) = m := by
        ext; dsimp only; omega
      have hlt := hspec.2.2.1 m hm
      rw [h_idx]; omega
    · rw [deltaMap_X_ge hi hj hb hc hac hdb q' (by omega),
        gammaMap_X_gt hi hj q hq (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨m.1 + 1 - 1, by omega⟩ : Fin i) = m := by ext; simp
      rw [h_idx]; omega
  · ext m
    rcases lt_trichotomy m.1 (gammaI q hq).1 with hm | hm | hm
    · rw [deltaMap_Y_lt hi hj hb hc hac hdb q' (by omega), hβ_eq]
      have hmk : (⟨(deltaI hi hj hac hdb q').1 - 1 - m.1,
          by have := (deltaI hi hj hac hdb q').isLt; omega⟩ : Fin (i - 1)) =
          ⟨(gammaI q hq).1 - 1 - m.1, by omega⟩ := Fin.ext (by simp [hI'_val])
      rw [hmk, gammaMap_Y_lt hi hj q hq (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨(gammaI q hq).1 - 1 - ((gammaI q hq).1 - 1 - m.1), by omega⟩ : Fin i) = m := by
        ext; dsimp only; omega
      have hlt := incSeq_strictMono_val q.2.1 (show m < gammaI q hq from hm)
      rw [h_idx]; omega
    · rw [deltaMap_Y_eq hi hj hb hc hac hdb q' (by omega), hβ_eq, Fin.ext hm]
    · rw [deltaMap_Y_gt hi hj hb hc hac hdb q' (by omega),
        gammaMap_Y_ge hi hj q hq (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨m.1 - 1 + 1, by omega⟩ : Fin i) = m := by ext; dsimp only; omega
      have hpos := incSeq_pos q.2.1 m
      rw [h_idx]; omega
  · ext m
    rcases lt_trichotomy m.1 (gammaJ q hq).1 with hm | hm | hm
    · rw [deltaMap_U_lt hi hj hb hc hac hdb q' (by omega), hα_eq]
      have hmk : (⟨(deltaJ hi hj hac hdb q').1 - 1 - m.1,
          by have := (deltaJ hi hj hac hdb q').isLt; omega⟩ : Fin (j - 1)) =
          ⟨(gammaJ q hq).1 - 1 - m.1, by omega⟩ := Fin.ext (by simp [hJ'_val])
      rw [hmk, gammaMap_U_lt hi hj q hq (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨(gammaJ q hq).1 - 1 - ((gammaJ q hq).1 - 1 - m.1), by omega⟩ : Fin j) = m := by
        ext; dsimp only; omega
      have hlt := incSeq_strictMono_val q.2.2.1 (show m < gammaJ q hq from hm)
      rw [h_idx]; omega
    · rw [deltaMap_U_eq hi hj hb hc hac hdb q' (by omega), hα_eq, Fin.ext hm]
    · rw [deltaMap_U_gt hi hj hb hc hac hdb q' (by omega),
        gammaMap_U_ge hi hj q hq (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨m.1 - 1 + 1, by omega⟩ : Fin j) = m := by ext; dsimp only; omega
      have hpos := incSeq_pos q.2.2.1 m
      rw [h_idx]; omega
  · ext m
    rcases lt_or_ge m.1 (gammaJ q hq).1 with hm | hm
    · rw [deltaMap_V_lt hi hj hb hc hac hdb q' (by omega), hβ_eq]
      have hmk : (⟨(deltaJ hi hj hac hdb q').1 - 1 - m.1, by omega⟩ : Fin (j + 1)) =
          ⟨(gammaJ q hq).1 - 1 - m.1, by omega⟩ := Fin.ext (by simp [hJ'_val])
      rw [hmk, gammaMap_V_lt hi hj q hq (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨(gammaJ q hq).1 - 1 - ((gammaJ q hq).1 - 1 - m.1), by omega⟩ : Fin j) = m := by
        ext; dsimp only; omega
      have hlt := hspec.2.2.2 m hm
      rw [h_idx]; omega
    · rw [deltaMap_V_ge hi hj hb hc hac hdb q' (by omega),
        gammaMap_V_gt hi hj q hq (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨m.1 + 1 - 1, by omega⟩ : Fin j) = m := by ext; simp
      rw [h_idx]; omega

private lemma gammaMap_deltaMap {a b c d i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b)
    (q' : ReflQuad a b c d i j) :
    gammaMap hi hj (deltaMap hi hj hb hc hac hdb q')
      (isCrossingQuad_deltaMap hi hj hb hc hac hdb q') = q' := by
  let I' := deltaI hi hj hac hdb q'; let J' := deltaJ hi hj hac hdb q'
  let q := deltaMap hi hj hb hc hac hdb q'
  let hq := isCrossingQuad_deltaMap hi hj hb hc hac hdb q'
  have hspec := delta_spec hi hj hac hdb q'
  have hPIJ_q : gammaP q I' J' := by
    refine ⟨?_, ?_⟩
    · rw [deltaMap_U_eq hi hj hb hc hac hdb q' rfl, deltaMap_X_ge hi hj hb hc hac hdb q' le_rfl]
      have hlt := incSeq_strictMono_val q'.1
        (show (⟨(deltaI hi hj hac hdb q').1,
          Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩ : Fin (i + 1)) <
          ⟨(deltaI hi hj hac hdb q').1 + 1, by omega⟩ from Nat.lt_succ_self _)
      omega
    · rw [deltaMap_Y_eq hi hj hb hc hac hdb q' rfl, deltaMap_V_ge hi hj hb hc hac hdb q' le_rfl]
      have hlt := incSeq_strictMono_val q'.2.2.2
        (show (⟨(deltaJ hi hj hac hdb q').1,
          Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩ : Fin (j + 1)) <
          ⟨(deltaJ hi hj hac hdb q').1 + 1, by omega⟩ from Nat.lt_succ_self _)
      omega
  have hP_min : ∀ h l, gammaP q h l → I' ≤ h ∧ J' ≤ l := fun h l hl ↦ by
    rcases hl with ⟨hUX, hYV⟩
    by_cases hh : h.1 < I'.1 <;> by_cases hl' : l.1 < J'.1
    · rw [deltaMap_U_lt hi hj hb hc hac hdb q' hl',
        deltaMap_X_lt hi hj hb hc hac hdb q' hh] at hUX
      rw [deltaMap_Y_lt hi hj hb hc hac hdb q' hh,
        deltaMap_V_lt hi hj hb hc hac hdb q' hl'] at hYV
      dsimp only [I', J'] at hUX hYV hh hl'
      have h1 := incSeq_strictMono_val q'.1
        (Fin.lt_def.mpr (by dsimp only; omega) :
          (⟨(deltaI hi hj hac hdb q').1 - 1 - h.1, by omega⟩ : Fin (i + 1)) <
            ⟨(deltaI hi hj hac hdb q').1, Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩)
      have h2 := incSeq_strictMono_val q'.2.2.2
        (Fin.lt_def.mpr (by dsimp only; omega) :
          (⟨(deltaJ hi hj hac hdb q').1 - 1 - l.1, by omega⟩ : Fin (j + 1)) <
            ⟨(deltaJ hi hj hac hdb q').1, Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩)
      have hj_sub : (deltaJ hi hj hac hdb q').1 - 1 - l.1 < j - 1 := by
        have := (deltaJ hi hj hac hdb q').isLt; omega
      have hi_sub : (deltaI hi hj hac hdb q').1 - 1 - h.1 < i - 1 := by
        have := (deltaI hi hj hac hdb q').isLt; omega
      have h3 : (q'.2.2.1 ⟨(deltaJ hi hj hac hdb q').1 - 1 - l.1, hj_sub⟩).1 <
          (q'.1 ⟨(deltaI hi hj hac hdb q').1,
            Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩).1 := by
        simpa [auxTail, hj_sub] using
          hspec.2.2.2 ⟨(deltaJ hi hj hac hdb q').1 - 1 - l.1, by omega⟩
            (Fin.lt_def.mpr (by dsimp only; omega))
      have h4 : (q'.2.1 ⟨(deltaI hi hj hac hdb q').1 - 1 - h.1, hi_sub⟩).1 <
          (q'.2.2.2 ⟨(deltaJ hi hj hac hdb q').1,
            Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩).1 := by
        simpa [auxTail, hi_sub] using
          hspec.2.2.1 ⟨(deltaI hi hj hac hdb q').1 - 1 - h.1, by omega⟩
            (Fin.lt_def.mpr (by dsimp only; omega))
      have hP'_back : deltaP q' ⟨(deltaI hi hj hac hdb q').1 - 1 - h.1, by omega⟩
          ⟨(deltaJ hi hj hac hdb q').1 - 1 - l.1, by omega⟩ := by
        dsimp only [deltaP]
        simp only [auxTail, hj_sub, hi_sub, ↓reduceDIte]
        exact ⟨by omega, by omega⟩
      have hcontra := (hspec.2.1 _ _ hP'_back).1
      change (deltaI hi hj hac hdb q').1 ≤ (deltaI hi hj hac hdb q').1 - 1 - h.1 at hcontra; omega
    · have hleJ : J'.1 ≤ l.1 := Nat.le_of_not_lt hl'
      have hU_J : (q.2.2.1 J').1 =
          (q'.1 ⟨(deltaI hi hj hac hdb q').1,
            Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩).1 :=
        deltaMap_U_eq hi hj hb hc hac hdb q' rfl
      have hU_ge' : (q'.1 ⟨(deltaI hi hj hac hdb q').1,
          Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩).1 ≤ (q.2.2.1 l).1 := by
        rw [← hU_J]
        exact incSeq_monotone_val q.2.2.1 hleJ
      rw [deltaMap_X_lt hi hj hb hc hac hdb q' hh] at hUX
      have hpos := incSeq_pos q'.1 ⟨(deltaI hi hj hac hdb q').1 - 1 - h.1, by omega⟩
      have hX_pos := incSeq_pos q'.1
        ⟨(deltaI hi hj hac hdb q').1, Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩
      dsimp only [I', J'] at hUX hU_ge' ⊢
      omega
    · have hleI : I'.1 ≤ h.1 := Nat.le_of_not_lt hh
      have hY_I : (q.2.1 I').1 =
          (q'.2.2.2 ⟨(deltaJ hi hj hac hdb q').1,
            Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩).1 :=
        deltaMap_Y_eq hi hj hb hc hac hdb q' rfl
      have hY_ge' : (q'.2.2.2 ⟨(deltaJ hi hj hac hdb q').1,
          Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩).1 ≤ (q.2.1 h).1 := by
        rw [← hY_I]
        exact incSeq_monotone_val q.2.1 hleI
      rw [deltaMap_V_lt hi hj hb hc hac hdb q' hl'] at hYV
      have hpos := incSeq_pos q'.2.2.2 ⟨(deltaJ hi hj hac hdb q').1 - 1 - l.1, by omega⟩
      have hV_pos := incSeq_pos q'.2.2.2
        ⟨(deltaJ hi hj hac hdb q').1, Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩
      dsimp only [I', J'] at hYV hY_ge' ⊢
      omega
    · exact ⟨Nat.le_of_not_lt hh, Nat.le_of_not_lt hl'⟩
  obtain ⟨hI_eq, hJ_eq⟩ := gamma_eq_iff q hq hPIJ_q hP_min
  have hI_val : (gammaI q hq).1 = (deltaI hi hj hac hdb q').1 := congrArg Fin.val hI_eq
  have hJ_val : (gammaJ q hq).1 = (deltaJ hi hj hac hdb q').1 := congrArg Fin.val hJ_eq
  have hU_at : (q.2.2.1 (gammaJ q hq)).1 =
      (q'.1 ⟨(deltaI hi hj hac hdb q').1,
        Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩).1 := by
    rw [hJ_eq]; exact deltaMap_U_eq hi hj hb hc hac hdb q' rfl
  have hY_at : (q.2.1 (gammaI q hq)).1 =
      (q'.2.2.2 ⟨(deltaJ hi hj hac hdb q').1,
        Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩).1 := by
    rw [hI_eq]; exact deltaMap_Y_eq hi hj hb hc hac hdb q' rfl
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · ext m
    rcases lt_trichotomy m.1 (deltaI hi hj hac hdb q').1 with hm | hm | hm
    · rw [gammaMap_X_lt hi hj q hq (by omega), hU_at]
      have hmk : (⟨(gammaI q hq).1 - 1 - m.1, by omega⟩ : Fin i) =
          ⟨(deltaI hi hj hac hdb q').1 - 1 - m.1, by omega⟩ := Fin.ext (by simp [hI_val])
      rw [hmk, deltaMap_X_lt hi hj hb hc hac hdb q' (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨(deltaI hi hj hac hdb q').1 - 1 - ((deltaI hi hj hac hdb q').1 - 1 - m.1),
          by omega⟩ : Fin (i + 1)) = m := by ext; dsimp only; omega
      have hlt := incSeq_strictMono_val q'.1
        (show m < ⟨(deltaI hi hj hac hdb q').1,
          Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩ from hm)
      rw [h_idx]; omega
    · rw [gammaMap_X_eq hi hj q hq (by omega), hU_at,
        show m = ⟨(deltaI hi hj hac hdb q').1,
          Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩ from Fin.ext hm]
    · rw [gammaMap_X_gt hi hj q hq (by omega),
        deltaMap_X_ge hi hj hb hc hac hdb q' (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨m.1 - 1 + 1, by omega⟩ : Fin (i + 1)) = m := by ext; dsimp only; omega
      have hpos := incSeq_pos q'.1 m
      rw [h_idx]; omega
  · ext m
    rcases lt_or_ge m.1 (deltaI hi hj hac hdb q').1 with hm | hm
    · rw [gammaMap_Y_lt hi hj q hq (by omega), hY_at]
      have hmk : (⟨(gammaI q hq).1 - 1 - m.1, by omega⟩ : Fin i) =
          ⟨(deltaI hi hj hac hdb q').1 - 1 - m.1, by omega⟩ := Fin.ext (by simp [hI_val])
      rw [hmk, deltaMap_Y_lt hi hj hb hc hac hdb q' (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨(deltaI hi hj hac hdb q').1 - 1 - ((deltaI hi hj hac hdb q').1 - 1 - m.1),
          by omega⟩ : Fin (i - 1)) = m := by ext; dsimp only; omega
      have hlt : (q'.2.1 m).1 <
          (q'.2.2.2 ⟨(deltaJ hi hj hac hdb q').1,
            Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩).1 := by
        simpa [auxTail, m.2] using hspec.2.2.1 ⟨m.1, by omega⟩ hm
      rw [h_idx]; omega
    · rw [gammaMap_Y_ge hi hj q hq (by omega),
        deltaMap_Y_gt hi hj hb hc hac hdb q' (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨m.1 + 1 - 1, by omega⟩ : Fin (i - 1)) = m := by ext; simp
      rw [h_idx]; omega
  · ext m
    rcases lt_or_ge m.1 (deltaJ hi hj hac hdb q').1 with hm | hm
    · rw [gammaMap_U_lt hi hj q hq (by omega), hU_at]
      have hmk : (⟨(gammaJ q hq).1 - 1 - m.1, by omega⟩ : Fin j) =
          ⟨(deltaJ hi hj hac hdb q').1 - 1 - m.1, by omega⟩ := Fin.ext (by simp [hJ_val])
      rw [hmk, deltaMap_U_lt hi hj hb hc hac hdb q' (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨(deltaJ hi hj hac hdb q').1 - 1 - ((deltaJ hi hj hac hdb q').1 - 1 - m.1),
          by omega⟩ : Fin (j - 1)) = m := by ext; dsimp only; omega
      have hlt : (q'.2.2.1 m).1 <
          (q'.1 ⟨(deltaI hi hj hac hdb q').1,
            Nat.lt_succ_of_lt (deltaI hi hj hac hdb q').2⟩).1 := by
        simpa [auxTail, m.2] using hspec.2.2.2 ⟨m.1, by omega⟩ hm
      rw [h_idx]; omega
    · rw [gammaMap_U_ge hi hj q hq (by omega),
        deltaMap_U_gt hi hj hb hc hac hdb q' (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨m.1 + 1 - 1, by omega⟩ : Fin (j - 1)) = m := by ext; simp
      rw [h_idx]; omega
  · ext m
    rcases lt_trichotomy m.1 (deltaJ hi hj hac hdb q').1 with hm | hm | hm
    · rw [gammaMap_V_lt hi hj q hq (by omega), hY_at]
      have hmk : (⟨(gammaJ q hq).1 - 1 - m.1, by omega⟩ : Fin j) =
          ⟨(deltaJ hi hj hac hdb q').1 - 1 - m.1, by omega⟩ := Fin.ext (by simp [hJ_val])
      rw [hmk, deltaMap_V_lt hi hj hb hc hac hdb q' (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨(deltaJ hi hj hac hdb q').1 - 1 - ((deltaJ hi hj hac hdb q').1 - 1 - m.1),
          by omega⟩ : Fin (j + 1)) = m := by ext; dsimp only; omega
      have hlt := incSeq_strictMono_val q'.2.2.2
        (show m < ⟨(deltaJ hi hj hac hdb q').1,
          Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩ from hm)
      rw [h_idx]; omega
    · rw [gammaMap_V_eq hi hj q hq (by omega), hY_at,
        show m = ⟨(deltaJ hi hj hac hdb q').1,
          Nat.lt_succ_of_lt (deltaJ hi hj hac hdb q').2⟩ from Fin.ext hm]
    · rw [gammaMap_V_gt hi hj q hq (by omega),
        deltaMap_V_ge hi hj hb hc hac hdb q' (by dsimp only; omega)]
      dsimp only
      have h_idx : (⟨m.1 - 1 + 1, by omega⟩ : Fin (j + 1)) = m := by ext; dsimp only; omega
      have hpos := incSeq_pos q'.2.2.2 m
      rw [h_idx]; omega

/-- Number of crossing quadruples `(X, Y, U, V)` equals the reflection correction term
`\binom{a+1}{i+1}\binom{b-1}{i-1}\binom{c-1}{j-1}\binom{d+1}{j+1}` when `1 ≤ b`, `1 ≤ c`,
`a ≤ c`, and `d ≤ b`. -/
theorem card_crossing_quadruples {a b c d i j : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) :
    ((Finset.univ : Finset (IncSeq a i × IncSeq b i × IncSeq c j × IncSeq d j)).filter
        fun q : IncSeq a i × IncSeq b i × IncSeq c j × IncSeq d j ↦
          IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2).card =
      chooseZ (a + 1) ((i : ℤ) + 1) * chooseZ (b - 1) ((i : ℤ) - 1) *
        chooseZ (c - 1) ((j : ℤ) - 1) * chooseZ (d + 1) ((j : ℤ) + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hfilt :
        ((Finset.univ : Finset (Quad a b c d 0 j)).filter
          fun q : Quad a b c d 0 j ↦ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro q _ ⟨h, -⟩
      exact Fin.elim0 h
    rw [hfilt, Finset.card_empty]
    simp
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hfilt :
        ((Finset.univ : Finset (Quad a b c d i 0)).filter
          fun q : Quad a b c d i 0 ↦ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro q _ ⟨_, l, -⟩
      exact Fin.elim0 l
    rw [hfilt, Finset.card_empty]
    simp
  have hi_eq : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
  have hj_eq : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
  rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, hi_eq, hj_eq,
    show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
    chooseZ_natCast, chooseZ_natCast, chooseZ_natCast, chooseZ_natCast]
  let S := (Finset.univ : Finset (Quad a b c d i j)).filter
    fun q : Quad a b c d i j ↦ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2
  have hcard_S : S.card =
      Fintype.card {q : Quad a b c d i j // IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2} := by
    rw [← Fintype.card_coe S]
    refine Fintype.card_congr
      { toFun := fun q ↦ ⟨q.1, (Finset.mem_filter.mp q.2).2⟩
        invFun := fun q ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have heq_target : Fintype.card (ReflQuad a b c d i j) =
      (a + 1).choose (i + 1) * (b - 1).choose (i - 1) * (c - 1).choose (j - 1) *
        (d + 1).choose (j + 1) := by
    simp only [Fintype.card_prod, card_incSeq]
    ring
  rw [hcard_S, ← heq_target]
  exact Fintype.card_congr
    { toFun := fun q ↦ gammaMap hi hj q.1 q.2
      invFun := fun q' ↦ ⟨deltaMap hi hj hb hc hac hdb q',
        isCrossingQuad_deltaMap hi hj hb hc hac hdb q'⟩
      left_inv := fun q ↦ Subtype.ext (deltaMap_gammaMap hi hj hb hc hac hdb q.1 q.2)
      right_inv := fun q' ↦ gammaMap_deltaMap hi hj hb hc hac hdb q' }

/-- Number of noncrossing quadruples `(X, Y, U, V)` of strictly increasing sequences when `1 ≤ b`,
`1 ≤ c`, `a ≤ c`, and `d ≤ b`. -/
theorem card_noncrossing_quadruples {a b c d i j : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) :
    ((Finset.univ : Finset (IncSeq a i × IncSeq b i × IncSeq c j × IncSeq d j)).filter
        fun q : IncSeq a i × IncSeq b i × IncSeq c j × IncSeq d j ↦
          ¬ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2).card =
      a.choose i * b.choose i * c.choose j * d.choose j -
        chooseZ (a + 1) ((i : ℤ) + 1) * chooseZ (b - 1) ((i : ℤ) - 1) *
          chooseZ (c - 1) ((j : ℤ) - 1) * chooseZ (d + 1) ((j : ℤ) + 1) := by
  have hpart :
      ((Finset.univ : Finset (Quad a b c d i j)).filter
          fun q : Quad a b c d i j ↦ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2).card +
        ((Finset.univ : Finset (Quad a b c d i j)).filter
          fun q : Quad a b c d i j ↦ ¬ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2).card =
        (Finset.univ : Finset (Quad a b c d i j)).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _q ∈ (Finset.univ : Finset (Quad a b c d i j)), 1
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> ring
    · simp
  have huniv : (Finset.univ : Finset (Quad a b c d i j)).card =
      a.choose i * b.choose i * c.choose j * d.choose j := by
    rw [Finset.card_univ]
    simp only [Fintype.card_prod, card_incSeq]
    ring
  rw [card_crossing_quadruples hb hc hac hdb, huniv] at hpart
  rw [← hpart, Nat.add_sub_cancel_left]

/-- Real-valued version of `card_noncrossing_quadruples` avoiding truncated natural-number
subtraction. -/
theorem card_noncrossing_quadruples_cast {a b c d i j : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) :
    (((Finset.univ : Finset (IncSeq a i × IncSeq b i × IncSeq c j × IncSeq d j)).filter
        fun q : IncSeq a i × IncSeq b i × IncSeq c j × IncSeq d j ↦
          ¬ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2).card : ℝ) =
      ((a.choose i * b.choose i * c.choose j * d.choose j : ℕ) : ℝ) -
        ((chooseZ (a + 1) ((i : ℤ) + 1) * chooseZ (b - 1) ((i : ℤ) - 1) *
          chooseZ (c - 1) ((j : ℤ) - 1) * chooseZ (d + 1) ((j : ℤ) + 1) : ℕ) : ℝ) := by
  have hcross_le :
      chooseZ (a + 1) ((i : ℤ) + 1) * chooseZ (b - 1) ((i : ℤ) - 1) *
          chooseZ (c - 1) ((j : ℤ) - 1) * chooseZ (d + 1) ((j : ℤ) + 1) ≤
        a.choose i * b.choose i * c.choose j * d.choose j := by
    rw [← card_crossing_quadruples hb hc hac hdb]
    have hle := Finset.card_filter_le
      (Finset.univ : Finset (Quad a b c d i j))
      (fun q : Quad a b c d i j ↦ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2)
    simpa [Fintype.card_prod, card_incSeq, mul_assoc] using hle
  rw [card_noncrossing_quadruples hb hc hac hdb, Nat.cast_sub hcross_le]

end Papers.arxiv_2609_25717
