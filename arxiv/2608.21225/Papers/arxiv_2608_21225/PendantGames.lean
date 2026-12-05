module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Daniel P. Johnston, Sandi
   Klavžar, "Domination game and total domination game played on Sierpiński graphs",
   arXiv:2608.21225, https://arxiv.org/abs/2608.21225. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DominationGame.Basic
public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.Complete

/-!
# Auxiliary Pendant-Extended Sierpiński Graphs and Exact Domination Game Values

Auxiliary pendant-extended graphs $\Gamma_p$ and $\Gamma_p^-$ over the two-dimensional classical
Sierpiński graph $S_p^2 = ((⊤ : \mathrm{SimpleGraph}\;(\mathrm{Fin}\;p)).\mathrm{sierpinskiGraph}\;
2)$, together with exact game domination values on $\Gamma_p \mid X_p$ and $\Gamma_p^- \mid X_p^-$
and the corresponding Staller-pass upper bounds.

## Main declarations

- **Auxiliary graphs $\Gamma_p$ and $\Gamma_p^-$**:
  - `Papers.arxiv_2608_21225.sierpinskiGamma`,
    `Papers.arxiv_2608_21225.sierpinskiGamma_def`,
    `Papers.arxiv_2608_21225.sierpinskiGamma_adj_inl_inl`,
    `Papers.arxiv_2608_21225.sierpinskiGamma_adj_inl_inr`,
    `Papers.arxiv_2608_21225.sierpinskiGamma_adj_inr_inl`,
    `Papers.arxiv_2608_21225.sierpinskiGamma_adj_inr_inr`,
    `Papers.arxiv_2608_21225.sierpinskiGamma_adj`,
    `Papers.arxiv_2608_21225.instDecidableRelSierpinskiGammaAdj`,
    `Papers.arxiv_2608_21225.sierpinskiGammaPendants`,
    `Papers.arxiv_2608_21225.sierpinskiGammaPendants_def`,
    `Papers.arxiv_2608_21225.mem_sierpinskiGammaPendants`.
  - `Papers.arxiv_2608_21225.sierpinskiGammaMinus`,
    `Papers.arxiv_2608_21225.sierpinskiGammaMinus_def`,
    `Papers.arxiv_2608_21225.sierpinskiGammaMinus_adj_inl_inl`,
    `Papers.arxiv_2608_21225.sierpinskiGammaMinus_adj_inl_inr`,
    `Papers.arxiv_2608_21225.sierpinskiGammaMinus_adj_inr_inl`,
    `Papers.arxiv_2608_21225.sierpinskiGammaMinus_adj_inr_inr`,
    `Papers.arxiv_2608_21225.sierpinskiGammaMinus_adj`,
    `Papers.arxiv_2608_21225.instDecidableRelSierpinskiGammaMinusAdj`,
    `Papers.arxiv_2608_21225.sierpinskiGammaMinusPendants`,
    `Papers.arxiv_2608_21225.sierpinskiGammaMinusPendants_def`,
    `Papers.arxiv_2608_21225.mem_sierpinskiGammaMinusPendants`.
- **Exact values and Staller-pass bounds on $\Gamma_p \mid X_p$ and $\Gamma_p^- \mid X_p^-$**:
  - `Papers.arxiv_2608_21225.stallerPassGameDominationNumberFrom_sierpinskiGamma_le`,
    `Papers.arxiv_2608_21225.stallerPassStallerGameDominationNumberFrom_sierpinskiGamma_le`,
    `Papers.arxiv_2608_21225.stallerPassGameDominationNumberFrom_sierpinskiGammaMinus_le`,
    `Papers.arxiv_2608_21225.stallerPassStallerGameDominationNumberFrom_sierpinskiGammaMinus_le`.
  - `Papers.arxiv_2608_21225.gameDominationNumberFrom_sierpinskiGamma`,
    `Papers.arxiv_2608_21225.stallerGameDominationNumberFrom_sierpinskiGamma`,
    `Papers.arxiv_2608_21225.gameDominationNumberFrom_sierpinskiGammaMinus`,
    `Papers.arxiv_2608_21225.stallerGameDominationNumberFrom_sierpinskiGammaMinus`.

## Source correspondence

Corresponds to `arXiv:2608.21225` (`main.tex`):
- Section 2 auxiliary graphs $\Gamma_p$, $X_p$, $\Gamma_p^-$, $X_p^-$ (`main.tex:144-145`):
  `Papers.arxiv_2608_21225.sierpinskiGamma`,
  `Papers.arxiv_2608_21225.sierpinskiGammaPendants`,
  `Papers.arxiv_2608_21225.sierpinskiGammaMinus`,
  `Papers.arxiv_2608_21225.sierpinskiGammaMinusPendants`.
- Lemma 3.1:
  `Papers.arxiv_2608_21225.gameDominationNumberFrom_sierpinskiGamma`,
  `Papers.arxiv_2608_21225.stallerGameDominationNumberFrom_sierpinskiGamma`,
  `Papers.arxiv_2608_21225.gameDominationNumberFrom_sierpinskiGammaMinus`,
  `Papers.arxiv_2608_21225.stallerGameDominationNumberFrom_sierpinskiGammaMinus`,
  `Papers.arxiv_2608_21225.stallerPassGameDominationNumberFrom_sierpinskiGamma_le`,
  `Papers.arxiv_2608_21225.stallerPassStallerGameDominationNumberFrom_sierpinskiGamma_le`,
  `Papers.arxiv_2608_21225.stallerPassGameDominationNumberFrom_sierpinskiGammaMinus_le`,
  `Papers.arxiv_2608_21225.stallerPassStallerGameDominationNumberFrom_sierpinskiGammaMinus_le`.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_21225

open SimpleGraph

/-! ### 1. Auxiliary Graphs $\Gamma_p$ and $\Gamma_p^-$ and Neighborhoods in $S_p^2$ -/

section AuxiliaryGraphs

/-- The auxiliary graph $\Gamma_p$ obtained from `((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2)` by
attaching a pendant vertex `Sum.inr i` (`i : Fin p`) to each extreme vertex
`Sum.inl (SimpleGraph.sierpinskiExtreme p 2 i)`. -/
def sierpinskiGamma (p : ℕ) : SimpleGraph ((Fin 2 → Fin p) ⊕ Fin p) where
  Adj
    | Sum.inl u, Sum.inl v => ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v
    | Sum.inl u, Sum.inr i => u = sierpinskiExtreme p 2 i
    | Sum.inr i, Sum.inl u => u = sierpinskiExtreme p 2 i
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (u | i) (v | j) h <;> [exact h.symm; exact h; exact h; exact h]⟩
  loopless := ⟨by
    rintro (u | i) h
    exacts [((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).loopless.irrefl u h, h]⟩

/-- Definitional expansion of `sierpinskiGamma`. -/
theorem sierpinskiGamma_def (p : ℕ) :
    sierpinskiGamma p =
      { Adj := fun x y ↦ match x, y with
          | Sum.inl u, Sum.inl v => ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v
          | Sum.inl u, Sum.inr i => u = sierpinskiExtreme p 2 i
          | Sum.inr i, Sum.inl u => u = sierpinskiExtreme p 2 i
          | Sum.inr _, Sum.inr _ => False
        symm := ⟨by rintro (u | i) (v | j) h <;> [exact h.symm; exact h; exact h; exact h]⟩
        loopless := ⟨by
          rintro (u | i) h
          exacts [((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).loopless.irrefl u h, h]⟩ } := by
  rfl

/-- Adjacency between two base vertices in `sierpinskiGamma`. -/
@[simp, grind =] theorem sierpinskiGamma_adj_inl_inl {p : ℕ} {u v : Fin 2 → Fin p} :
    (sierpinskiGamma p).Adj (Sum.inl u) (Sum.inl v) ↔
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v := Iff.rfl

/-- Adjacency from a base vertex to a pendant vertex in `sierpinskiGamma`. -/
@[simp, grind =] theorem sierpinskiGamma_adj_inl_inr {p : ℕ} {u : Fin 2 → Fin p} {i : Fin p} :
    (sierpinskiGamma p).Adj (Sum.inl u) (Sum.inr i) ↔ u = sierpinskiExtreme p 2 i := Iff.rfl

/-- Adjacency from a pendant vertex to a base vertex in `sierpinskiGamma`. -/
@[simp, grind =] theorem sierpinskiGamma_adj_inr_inl {p : ℕ} {i : Fin p} {u : Fin 2 → Fin p} :
    (sierpinskiGamma p).Adj (Sum.inr i) (Sum.inl u) ↔ u = sierpinskiExtreme p 2 i := Iff.rfl

/-- Two pendant vertices are never adjacent in `sierpinskiGamma`. -/
@[simp] theorem sierpinskiGamma_adj_inr_inr {p : ℕ} {i j : Fin p} :
    ¬ (sierpinskiGamma p).Adj (Sum.inr i) (Sum.inr j) := id

/-- Full adjacency characterization of `sierpinskiGamma`. -/
theorem sierpinskiGamma_adj {p : ℕ} {x y : (Fin 2 → Fin p) ⊕ Fin p} :
    (sierpinskiGamma p).Adj x y ↔
      (∃ u v, x = Sum.inl u ∧ y = Sum.inl v ∧
          ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v) ∨
        (∃ u i, x = Sum.inl u ∧ y = Sum.inr i ∧ u = sierpinskiExtreme p 2 i) ∨
        (∃ i u, x = Sum.inr i ∧ y = Sum.inl u ∧ u = sierpinskiExtreme p 2 i) := by
  rcases x with u | i <;> rcases y with v | j <;> simp

/-- Decidable adjacency for `sierpinskiGamma`. -/
instance instDecidableRelSierpinskiGammaAdj (p : ℕ) : DecidableRel (sierpinskiGamma p).Adj
  | Sum.inl u, Sum.inl v =>
      decidable_of_iff (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v)
        sierpinskiGamma_adj_inl_inl.symm
  | Sum.inl u, Sum.inr i =>
      decidable_of_iff (u = sierpinskiExtreme p 2 i) sierpinskiGamma_adj_inl_inr.symm
  | Sum.inr i, Sum.inl u =>
      decidable_of_iff (u = sierpinskiExtreme p 2 i) sierpinskiGamma_adj_inr_inl.symm
  | Sum.inr _, Sum.inr _ => isFalse sierpinskiGamma_adj_inr_inr

/-- The set $X_p$ of pendant vertices attached to
`((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2)` in `sierpinskiGamma p`. -/
def sierpinskiGammaPendants (p : ℕ) : Set ((Fin 2 → Fin p) ⊕ Fin p) := Set.range Sum.inr

/-- Definitional expansion of `sierpinskiGammaPendants`. -/
theorem sierpinskiGammaPendants_def (p : ℕ) :
    sierpinskiGammaPendants p = Set.range Sum.inr := by rfl

/-- Membership characterization for `sierpinskiGammaPendants`. -/
@[simp, grind =] theorem mem_sierpinskiGammaPendants {p : ℕ} {x : (Fin 2 → Fin p) ⊕ Fin p} :
    x ∈ sierpinskiGammaPendants p ↔ ∃ i : Fin p, Sum.inr i = x := Iff.rfl

/-- The auxiliary graph $\Gamma_p^-$ obtained from `((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2)`
by attaching pendant vertices `Sum.inr i` (`i : Fin (p - 1)`) to the first `p - 1` extreme vertices
`Sum.inl (SimpleGraph.sierpinskiExtreme p 2 ⟨i.1, _⟩)`. -/
def sierpinskiGammaMinus (p : ℕ) : SimpleGraph ((Fin 2 → Fin p) ⊕ Fin (p - 1)) where
  Adj
    | Sum.inl u, Sum.inl v => ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v
    | Sum.inl u, Sum.inr i => u = sierpinskiExtreme p 2 ⟨i.1, by omega⟩
    | Sum.inr i, Sum.inl u => u = sierpinskiExtreme p 2 ⟨i.1, by omega⟩
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (u | i) (v | j) h <;> [exact h.symm; exact h; exact h; exact h]⟩
  loopless := ⟨by
    rintro (u | i) h
    exacts [((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).loopless.irrefl u h, h]⟩

/-- Definitional expansion of `sierpinskiGammaMinus`. -/
theorem sierpinskiGammaMinus_def (p : ℕ) :
    sierpinskiGammaMinus p =
      { Adj := fun x y ↦ match x, y with
          | Sum.inl u, Sum.inl v => ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v
          | Sum.inl u, Sum.inr i => u = sierpinskiExtreme p 2 ⟨i.1, by omega⟩
          | Sum.inr i, Sum.inl u => u = sierpinskiExtreme p 2 ⟨i.1, by omega⟩
          | Sum.inr _, Sum.inr _ => False
        symm := ⟨by rintro (u | i) (v | j) h <;> [exact h.symm; exact h; exact h; exact h]⟩
        loopless := ⟨by
          rintro (u | i) h
          exacts [((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).loopless.irrefl u h, h]⟩ } := by
  rfl

/-- Adjacency between two base vertices in `sierpinskiGammaMinus`. -/
@[simp, grind =] theorem sierpinskiGammaMinus_adj_inl_inl {p : ℕ} {u v : Fin 2 → Fin p} :
    (sierpinskiGammaMinus p).Adj (Sum.inl u) (Sum.inl v) ↔
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v := Iff.rfl

/-- Adjacency from a base vertex to a pendant vertex in `sierpinskiGammaMinus`. -/
@[simp, grind =] theorem sierpinskiGammaMinus_adj_inl_inr {p : ℕ} {u : Fin 2 → Fin p}
    {i : Fin (p - 1)} :
    (sierpinskiGammaMinus p).Adj (Sum.inl u) (Sum.inr i) ↔
      u = sierpinskiExtreme p 2 ⟨i.1, by omega⟩ := Iff.rfl

/-- Adjacency from a pendant vertex to a base vertex in `sierpinskiGammaMinus`. -/
@[simp, grind =] theorem sierpinskiGammaMinus_adj_inr_inl {p : ℕ} {i : Fin (p - 1)}
    {u : Fin 2 → Fin p} :
    (sierpinskiGammaMinus p).Adj (Sum.inr i) (Sum.inl u) ↔
      u = sierpinskiExtreme p 2 ⟨i.1, by omega⟩ := Iff.rfl

/-- Two pendant vertices are never adjacent in `sierpinskiGammaMinus`. -/
@[simp] theorem sierpinskiGammaMinus_adj_inr_inr {p : ℕ} {i j : Fin (p - 1)} :
    ¬ (sierpinskiGammaMinus p).Adj (Sum.inr i) (Sum.inr j) := id

/-- Full adjacency characterization of `sierpinskiGammaMinus`. -/
theorem sierpinskiGammaMinus_adj {p : ℕ} {x y : (Fin 2 → Fin p) ⊕ Fin (p - 1)} :
    (sierpinskiGammaMinus p).Adj x y ↔
      (∃ u v, x = Sum.inl u ∧ y = Sum.inl v ∧
          ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v) ∨
        (∃ u i, x = Sum.inl u ∧ y = Sum.inr i ∧
          u = sierpinskiExtreme p 2 ⟨i.1, by omega⟩) ∨
        (∃ i u, x = Sum.inr i ∧ y = Sum.inl u ∧
          u = sierpinskiExtreme p 2 ⟨i.1, by omega⟩) := by
  rcases x with u | i <;> rcases y with v | j <;> simp

/-- Decidable adjacency for `sierpinskiGammaMinus`. -/
instance instDecidableRelSierpinskiGammaMinusAdj (p : ℕ) :
    DecidableRel (sierpinskiGammaMinus p).Adj
  | Sum.inl u, Sum.inl v =>
      decidable_of_iff (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v)
        sierpinskiGammaMinus_adj_inl_inl.symm
  | Sum.inl u, Sum.inr i =>
      decidable_of_iff (u = sierpinskiExtreme p 2 ⟨i.1, by omega⟩)
        sierpinskiGammaMinus_adj_inl_inr.symm
  | Sum.inr i, Sum.inl u =>
      decidable_of_iff (u = sierpinskiExtreme p 2 ⟨i.1, by omega⟩)
        sierpinskiGammaMinus_adj_inr_inl.symm
  | Sum.inr _, Sum.inr _ => isFalse sierpinskiGammaMinus_adj_inr_inr

/-- The set $X_p^-$ of pendant vertices attached to
`((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2)` in `sierpinskiGammaMinus p`. -/
def sierpinskiGammaMinusPendants (p : ℕ) : Set ((Fin 2 → Fin p) ⊕ Fin (p - 1)) :=
  Set.range Sum.inr

/-- Definitional expansion of `sierpinskiGammaMinusPendants`. -/
theorem sierpinskiGammaMinusPendants_def (p : ℕ) :
    sierpinskiGammaMinusPendants p = Set.range Sum.inr := by rfl

/-- Membership characterization for `sierpinskiGammaMinusPendants`. -/
@[simp, grind =] theorem mem_sierpinskiGammaMinusPendants {p : ℕ}
    {x : (Fin 2 → Fin p) ⊕ Fin (p - 1)} :
    x ∈ sierpinskiGammaMinusPendants p ↔ ∃ i : Fin (p - 1), Sum.inr i = x := Iff.rfl

private def pairWord {p : ℕ} (a b : Fin p) : Fin 2 → Fin p := fun t ↦ if t = 0 then a else b

@[simp] private lemma pairWord_zero {p : ℕ} (a b : Fin p) : pairWord a b 0 = a := rfl
@[simp] private lemma pairWord_one {p : ℕ} (a b : Fin p) : pairWord a b 1 = b := rfl

private lemma pairWord_eta {p : ℕ} (u : Fin 2 → Fin p) : pairWord (u 0) (u 1) = u := by
  ext t; fin_cases t <;> rfl

private lemma pairWord_self_eq_extreme {p : ℕ} (i : Fin p) :
    pairWord i i = sierpinskiExtreme p 2 i := by
  ext t; fin_cases t <;> simp

@[simp] private lemma pairWord_inj {p : ℕ} {a b c d : Fin p} :
    pairWord a b = pairWord c d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1⟩,
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩

private lemma sierpinskiGraph_two_adj_iff {p : ℕ} {u v : Fin 2 → Fin p} :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v ↔
      (u 0 = v 0 ∧ u 1 ≠ v 1) ∨ (u 0 ≠ v 0 ∧ u 1 = v 0 ∧ v 1 = u 0) := by
  rw [sierpinskiGraph_top_adj]
  constructor
  · rintro ⟨h, hlt, hne, hgt⟩
    fin_cases h
    · exact Or.inr ⟨hne, hgt 1 (by decide)⟩
    · exact Or.inl ⟨hlt 0 (by decide), hne⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1, h2⟩)
    · refine ⟨1, fun t ht ↦ ?_, h1, fun t ht ↦ absurd ht (by omega)⟩
      have ht0 : t = 0 := by omega
      rw [ht0]; exact h0
    · refine ⟨0, fun t ht ↦ absurd ht (by simp), h0, fun t ht ↦ ?_⟩
      have ht1 : t = 1 := by omega
      rw [ht1]; exact ⟨h1, h2⟩

private lemma mem_closedNeighborSet_sierpinskiGraph_two {p : ℕ} {u v : Fin 2 → Fin p} :
    v ∈ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet u ↔
      v 0 = u 0 ∨ (u 0 ≠ u 1 ∧ v = pairWord (u 1) (u 0)) := by
  rw [mem_closedNeighborSet, sierpinskiGraph_two_adj_iff]
  constructor
  · rintro (rfl | ⟨h0, _⟩ | ⟨h0, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inl h0.symm
    · refine Or.inr ⟨by rw [h1]; exact h0, ?_⟩
      rw [← pairWord_eta v, h1, h2]
  · rintro (h0 | ⟨hne, rfl⟩)
    · by_cases h1 : v 1 = u 1
      · left; rw [← pairWord_eta v, ← pairWord_eta u, h0, h1]
      · exact Or.inr (Or.inl ⟨h0.symm, Ne.symm h1⟩)
    · exact Or.inr (Or.inr ⟨hne, rfl, rfl⟩)

end AuxiliaryGraphs

/-! ### 2. Exact Values and Staller-Pass Bounds on $\Gamma_p$ and $\Gamma_p^-$ -/

section PendantGames

private def pendantGraph (p m : ℕ) (hm : m ≤ p) : SimpleGraph ((Fin 2 → Fin p) ⊕ Fin m) where
  Adj
    | Sum.inl u, Sum.inl v => ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v
    | Sum.inl u, Sum.inr i => u = sierpinskiExtreme p 2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt hm⟩
    | Sum.inr i, Sum.inl u => u = sierpinskiExtreme p 2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt hm⟩
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (u | i) (v | j) h <;> [exact h.symm; exact h; exact h; exact h]⟩
  loopless := ⟨by
    rintro (u | i) h
    exacts [((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).loopless.irrefl u h, h]⟩

@[simp] private lemma pendantGraph_adj_inl_inl {p m : ℕ} {hm : m ≤ p} {u v : Fin 2 → Fin p} :
    (pendantGraph p m hm).Adj (Sum.inl u) (Sum.inl v) ↔
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v := Iff.rfl

@[simp] private lemma pendantGraph_adj_inl_inr {p m : ℕ} {hm : m ≤ p} {u : Fin 2 → Fin p}
    {i : Fin m} :
    (pendantGraph p m hm).Adj (Sum.inl u) (Sum.inr i) ↔
      u = sierpinskiExtreme p 2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt hm⟩ := Iff.rfl

@[simp] private lemma pendantGraph_adj_inr_inl {p m : ℕ} {hm : m ≤ p} {i : Fin m}
    {u : Fin 2 → Fin p} :
    (pendantGraph p m hm).Adj (Sum.inr i) (Sum.inl u) ↔
      u = sierpinskiExtreme p 2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt hm⟩ := Iff.rfl

@[simp] private lemma pendantGraph_adj_inr_inr {p m : ℕ} {hm : m ≤ p} {i j : Fin m} :
    ¬ (pendantGraph p m hm).Adj (Sum.inr i) (Sum.inr j) := id

private lemma sierpinskiGamma_eq_pendantGraph (p : ℕ) :
    sierpinskiGamma p = pendantGraph p p le_rfl := by
  ext x y; rcases x with u | i <;> rcases y with v | j <;> simp

private lemma sierpinskiGammaMinus_eq_pendantGraph (p : ℕ) :
    sierpinskiGammaMinus p = pendantGraph p (p - 1) (Nat.sub_le p 1) := by
  ext x y; rcases x with u | i <;> rcases y with v | j <;> simp

private lemma ncard_compl_union_lt {p m : ℕ} {G : SimpleGraph ((Fin 2 → Fin p) ⊕ Fin m)}
    {A : Set ((Fin 2 → Fin p) ⊕ Fin m)} {w : (Fin 2 → Fin p) ⊕ Fin m}
    (hw : ¬ G.closedNeighborSet w ⊆ A) :
    ((A ∪ G.closedNeighborSet w)ᶜ).ncard < (Aᶜ).ncard := by
  obtain ⟨z, hzw, hzA⟩ := Set.not_subset.mp hw
  refine Set.ncard_lt_ncard ⟨fun _ hx hA ↦ hx (Or.inl hA), ?_⟩ (Set.toFinite _)
  exact fun hsub ↦ hsub hzA (Or.inr hzw)

private def pendantRemSet {p m : ℕ} (hm : m ≤ p) (c : Fin p)
    (A : Set ((Fin 2 → Fin p) ⊕ Fin m)) : Set (Fin p) :=
  {j | j ≠ c ∧ ¬ (pendantGraph p m hm).closedNeighborSet (Sum.inl (pairWord j c)) ⊆ A}

private lemma pendantRemSet_ncard_le {p m : ℕ} (hm : m ≤ p) (c : Fin p)
    (A : Set ((Fin 2 → Fin p) ⊕ Fin m)) : (pendantRemSet hm c A).ncard ≤ p - 1 := by
  have hsub : pendantRemSet hm c A ⊆ (Set.univ \ {c} : Set (Fin p)) :=
    fun _ hj ↦ ⟨trivial, hj.1⟩
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq ?_
  rw [Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Nat.card_fin, Set.ncard_singleton]

private lemma pendantRemSet_anti {p m : ℕ} {hm : m ≤ p} {c : Fin p}
    {A B : Set ((Fin 2 → Fin p) ⊕ Fin m)} (hAB : A ⊆ B) :
    pendantRemSet hm c B ⊆ pendantRemSet hm c A :=
  fun _ hj ↦ ⟨hj.1, fun hs ↦ hj.2 (hs.trans hAB)⟩

private lemma pendantRemSet_union_ncard_le {p m : ℕ} {hm : m ≤ p} {c j : Fin p}
    {A : Set ((Fin 2 → Fin p) ⊕ Fin m)} (hj : j ∈ pendantRemSet hm c A) :
    (pendantRemSet hm c
        (A ∪ (pendantGraph p m hm).closedNeighborSet (Sum.inl (pairWord j c)))).ncard ≤
      (pendantRemSet hm c A).ncard - 1 := by
  have hsub : pendantRemSet hm c
      (A ∪ (pendantGraph p m hm).closedNeighborSet (Sum.inl (pairWord j c))) ⊆
      pendantRemSet hm c A \ {j} := fun r hr ↦
    ⟨pendantRemSet_anti Set.subset_union_left hr, fun hrj ↦ by
      rw [Set.mem_singleton_iff] at hrj; subst hrj; exact hr.2 Set.subset_union_right⟩
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hj), Set.ncard_singleton]

private lemma subset_of_pendantRemSet_eq_empty {p m : ℕ} {hm : m ≤ p} {c : Fin p}
    {A : Set ((Fin 2 → Fin p) ⊕ Fin m)} (hX : Set.range Sum.inr ⊆ A)
    (hrem : pendantRemSet hm c A = ∅) {z : (Fin 2 → Fin p) ⊕ Fin m}
    (hz : z ≠ Sum.inl (pairWord c c)) : z ∈ A := by
  have hcov : ∀ j : Fin p, j ≠ c →
      (pendantGraph p m hm).closedNeighborSet (Sum.inl (pairWord j c)) ⊆ A := fun j hjc ↦ by
    by_contra hnot
    have hmem : j ∈ pendantRemSet hm c A := ⟨hjc, hnot⟩
    rw [hrem] at hmem; exact hmem
  rcases z with u | i
  · by_cases hu0 : u 0 = c
    · have hu1 : u 1 ≠ c := fun hu1 ↦ hz (by rw [← pairWord_eta u, hu0, hu1])
      refine hcov (u 1) hu1 ((mem_closedNeighborSet _ _ _).mpr (Or.inr ?_))
      rw [pendantGraph_adj_inl_inl, sierpinskiGraph_two_adj_iff]
      exact Or.inr ⟨by simpa [hu0] using hu1, by simp [hu0], by simp⟩
    · refine hcov (u 0) hu0 ((mem_closedNeighborSet _ _ _).mpr ?_)
      by_cases hu1 : u 1 = c
      · left; congr 1; conv_lhs => rw [← pairWord_eta u, hu1]
      · right; rw [pendantGraph_adj_inl_inl, sierpinskiGraph_two_adj_iff]
        exact Or.inl ⟨rfl, Ne.symm hu1⟩
  · exact hX ⟨i, rfl⟩

private lemma eq_univ_of_pendantRemSet_eq_empty {p m : ℕ} {hm : m ≤ p} {c : Fin p}
    {A : Set ((Fin 2 → Fin p) ⊕ Fin m)} (hX : Set.range Sum.inr ⊆ A)
    (hrem : pendantRemSet hm c A = ∅) (hc : Sum.inl (pairWord c c) ∈ A) : A = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun z ↦
    if hz : z = Sum.inl (pairWord c c) then hz ▸ hc else subset_of_pendantRemSet_eq_empty hX hrem hz

private lemma union_eq_univ_of_pendantRemSet_eq_empty {p m : ℕ} {hm : m ≤ p} {c : Fin p}
    {A : Set ((Fin 2 → Fin p) ⊕ Fin m)} (hX : Set.range Sum.inr ⊆ A)
    (hrem : pendantRemSet hm c A = ∅) {w : (Fin 2 → Fin p) ⊕ Fin m}
    (hw : ¬ (pendantGraph p m hm).closedNeighborSet w ⊆ A) :
    A ∪ (pendantGraph p m hm).closedNeighborSet w = Set.univ := by
  obtain ⟨z, hzw, hzA⟩ := Set.not_subset.mp hw
  have hzc : z = Sum.inl (pairWord c c) := by
    by_contra hne; exact hzA (subset_of_pendantRemSet_eq_empty hX hrem hne)
  subst hzc
  exact eq_univ_of_pendantRemSet_eq_empty (hX.trans Set.subset_union_left)
    (Set.eq_empty_of_subset (pendantRemSet_anti Set.subset_union_left) hrem) (Or.inr hzw)

private lemma stallerPass_le_of_extreme_mem {p m : ℕ} (hm : m ≤ p) (c : Fin p) :
    ∀ n : ℕ, ∀ A : Set ((Fin 2 → Fin p) ⊕ Fin m), (Aᶜ).ncard = n →
      Set.range Sum.inr ⊆ A → Sum.inl (pairWord c c) ∈ A →
      (pendantGraph p m hm).stallerPassGameDominationNumberFrom A ≤
          2 * (pendantRemSet hm c A).ncard - 1 ∧
        (pendantGraph p m hm).stallerPassStallerGameDominationNumberFrom A ≤
          2 * (pendantRemSet hm c A).ncard := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro A hmeas hX hc
  have hD : (pendantGraph p m hm).stallerPassGameDominationNumberFrom A ≤
      2 * (pendantRemSet hm c A).ncard - 1 := by
    by_cases hne : (pendantRemSet hm c A).Nonempty
    · obtain ⟨j, hj⟩ := hne
      have hpos : 1 ≤ (pendantRemSet hm c A).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨j, hj⟩
      have hstep := stallerPassGameDominationNumberFrom_le_one_add hj.2
      have hlt : ((A ∪ (pendantGraph p m hm).closedNeighborSet (Sum.inl (pairWord j c)))ᶜ).ncard <
          n := hmeas ▸ ncard_compl_union_lt hj.2
      have hih := (ih _ hlt _ rfl (hX.trans Set.subset_union_left) (Or.inl hc)).2
      have hrc := pendantRemSet_union_ncard_le hj
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [(pendantGraph p m hm).stallerPassGameDominationNumberFrom_of_eq_univ
        (eq_univ_of_pendantRemSet_eq_empty hX hne hc)]
      exact Nat.zero_le _
  refine ⟨hD, ?_⟩
  by_cases hA : A = Set.univ
  · rw [(pendantGraph p m hm).stallerPassStallerGameDominationNumberFrom_of_eq_univ hA]
    exact Nat.zero_le _
  · rcases eq_or_exists_move_stallerPassStallerGameDominationNumberFrom
        (G := pendantGraph p m hm) hA with hpass | ⟨w, hw, heq⟩
    · omega
    · have hlt : ((A ∪ (pendantGraph p m hm).closedNeighborSet w)ᶜ).ncard < n :=
        hmeas ▸ ncard_compl_union_lt hw
      have hih := (ih _ hlt _ rfl (hX.trans Set.subset_union_left) (Or.inl hc)).1
      have hrc : (pendantRemSet hm c (A ∪ (pendantGraph p m hm).closedNeighborSet w)).ncard ≤
          (pendantRemSet hm c A).ncard :=
        Set.ncard_le_ncard (pendantRemSet_anti Set.subset_union_left) (Set.toFinite _)
      have hneA : (pendantRemSet hm c A).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hA (eq_univ_of_pendantRemSet_eq_empty hX hemp hc)
      have hposA : 1 ≤ (pendantRemSet hm c A).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr hneA
      omega

private lemma stallerPass_le_general {p m : ℕ} (hm : m ≤ p) (c : Fin p) :
    ∀ n : ℕ, ∀ A : Set ((Fin 2 → Fin p) ⊕ Fin m), (Aᶜ).ncard = n →
      Set.range Sum.inr ⊆ A →
      (pendantGraph p m hm).stallerPassGameDominationNumberFrom A ≤
          max 1 (2 * (pendantRemSet hm c A).ncard) ∧
        (pendantGraph p m hm).stallerPassStallerGameDominationNumberFrom A ≤
          2 * (pendantRemSet hm c A).ncard + 1 := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro A hmeas hX
  have hD : (pendantGraph p m hm).stallerPassGameDominationNumberFrom A ≤
      max 1 (2 * (pendantRemSet hm c A).ncard) := by
    by_cases hne : (pendantRemSet hm c A).Nonempty
    · obtain ⟨j, hj⟩ := hne
      have hpos : 1 ≤ (pendantRemSet hm c A).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨j, hj⟩
      have hstep := stallerPassGameDominationNumberFrom_le_one_add hj.2
      have hlt : ((A ∪ (pendantGraph p m hm).closedNeighborSet (Sum.inl (pairWord j c)))ᶜ).ncard <
          n := hmeas ▸ ncard_compl_union_lt hj.2
      have hih := (ih _ hlt _ rfl (hX.trans Set.subset_union_left)).2
      have hrc := pendantRemSet_union_ncard_le hj
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      by_cases hA : A = Set.univ
      · rw [(pendantGraph p m hm).stallerPassGameDominationNumberFrom_of_eq_univ hA]; omega
      · obtain ⟨w, hw, heq⟩ :=
          exists_move_stallerPassGameDominationNumberFrom (G := pendantGraph p m hm) hA
        rw [heq, (pendantGraph p m hm).stallerPassStallerGameDominationNumberFrom_of_eq_univ
          (union_eq_univ_of_pendantRemSet_eq_empty hX hne hw)]
        omega
  refine ⟨hD, ?_⟩
  by_cases hA : A = Set.univ
  · rw [(pendantGraph p m hm).stallerPassStallerGameDominationNumberFrom_of_eq_univ hA]; omega
  · rcases eq_or_exists_move_stallerPassStallerGameDominationNumberFrom
        (G := pendantGraph p m hm) hA with hpass | ⟨w, hw, heq⟩
    · omega
    · by_cases hne : (pendantRemSet hm c A).Nonempty
      · have hpos : 1 ≤ (pendantRemSet hm c A).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr hne
        have hlt : ((A ∪ (pendantGraph p m hm).closedNeighborSet w)ᶜ).ncard < n :=
          hmeas ▸ ncard_compl_union_lt hw
        have hih := (ih _ hlt _ rfl (hX.trans Set.subset_union_left)).1
        have hrc : (pendantRemSet hm c (A ∪ (pendantGraph p m hm).closedNeighborSet w)).ncard ≤
            (pendantRemSet hm c A).ncard :=
          Set.ncard_le_ncard (pendantRemSet_anti Set.subset_union_left) (Set.toFinite _)
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [heq, (pendantGraph p m hm).stallerPassGameDominationNumberFrom_of_eq_univ
          (union_eq_univ_of_pendantRemSet_eq_empty hX hne hw)]
        omega

private lemma stallerPassStaller_pendantGraph_le {p m : ℕ} (hp : 3 ≤ p) (hm : m ≤ p) :
    (pendantGraph p m hm).stallerPassStallerGameDominationNumberFrom (Set.range Sum.inr) ≤
      2 * p - 2 := by
  let c₀ : Fin p := ⟨0, by omega⟩
  have hD0 : (pendantGraph p m hm).stallerPassGameDominationNumberFrom (Set.range Sum.inr) ≤
      2 * p - 2 := by
    have h1 := (stallerPass_le_general hm c₀ _ (Set.range Sum.inr) rfl subset_rfl).1
    have hrc := pendantRemSet_ncard_le hm c₀ (Set.range Sum.inr)
    omega
  have hXne : (Set.range Sum.inr : Set ((Fin 2 → Fin p) ⊕ Fin m)) ≠ Set.univ := fun huniv ↦ by
    have hmem : (Sum.inl (pairWord c₀ c₀) : (Fin 2 → Fin p) ⊕ Fin m) ∈ Set.range Sum.inr :=
      huniv ▸ Set.mem_univ _
    rcases hmem with ⟨i, ⟨⟩⟩
  rcases eq_or_exists_move_stallerPassStallerGameDominationNumberFrom
      (G := pendantGraph p m hm) hXne with hpass | ⟨w, _, heq⟩
  · exact hpass.trans_le hD0
  · let c : Fin p := match w with
      | Sum.inl u => u 0
      | Sum.inr i => ⟨i.1, Nat.lt_of_lt_of_le i.isLt hm⟩
    have hc_mem : Sum.inl (pairWord c c) ∈
        Set.range Sum.inr ∪ (pendantGraph p m hm).closedNeighborSet w := by
      right; rw [mem_closedNeighborSet]
      rcases w with u | i
      · change Sum.inl (pairWord (u 0) (u 0)) = Sum.inl u ∨
          (pendantGraph p m hm).Adj (Sum.inl u) (Sum.inl (pairWord (u 0) (u 0)))
        by_cases hu : u 1 = u 0
        · left; congr 1; conv_rhs => rw [← pairWord_eta u, hu]
        · right; rw [pendantGraph_adj_inl_inl, sierpinskiGraph_two_adj_iff]
          exact Or.inl ⟨rfl, hu⟩
      · right; rw [pendantGraph_adj_inr_inl]; exact pairWord_self_eq_extreme c
    have h1 := (stallerPass_le_of_extreme_mem hm c _
      (Set.range Sum.inr ∪ (pendantGraph p m hm).closedNeighborSet w) rfl
      Set.subset_union_left hc_mem).1
    have hrc := pendantRemSet_ncard_le hm c
      (Set.range Sum.inr ∪ (pendantGraph p m hm).closedNeighborSet w)
    omega

private def pendantCanon {p m : ℕ} (S : Finset (Fin p)) (E : Finset (Fin 2 → Fin p)) (b : Bool) :
    Set ((Fin 2 → Fin p) ⊕ Fin m) :=
  Set.range Sum.inr ∪
    {z | ∃ u : Fin 2 → Fin p, z = Sum.inl u ∧
      (u 0 ∈ S ∨ u ∈ E ∨ (b = true ∧ ∀ t : Fin 2, (u t).1 = 0))}

@[simp] private lemma inl_mem_pendantCanon {p m : ℕ} {S : Finset (Fin p)}
    {E : Finset (Fin 2 → Fin p)} {b : Bool} {u : Fin 2 → Fin p} :
    (Sum.inl u : (Fin 2 → Fin p) ⊕ Fin m) ∈ pendantCanon S E b ↔
      u 0 ∈ S ∨ u ∈ E ∨ (b = true ∧ ∀ t : Fin 2, (u t).1 = 0) := by
  simp [pendantCanon]

@[simp] private lemma inr_mem_pendantCanon {p m : ℕ} {S : Finset (Fin p)}
    {E : Finset (Fin 2 → Fin p)} {b : Bool} {i : Fin m} :
    (Sum.inr i : (Fin 2 → Fin p) ⊕ Fin m) ∈ pendantCanon S E b :=
  Or.inl ⟨i, rfl⟩

private lemma pendantCanon_mono {p m : ℕ} {S S' : Finset (Fin p)} {E E' : Finset (Fin 2 → Fin p)}
    {b : Bool} (hS : S ⊆ S') (hE : E ⊆ E') :
    (pendantCanon S E b : Set ((Fin 2 → Fin p) ⊕ Fin m)) ⊆ pendantCanon S' E' b := by
  rintro (u | i) hz
  · rw [inl_mem_pendantCanon] at hz ⊢
    exact hz.imp (fun h ↦ hS h) fun h ↦ h.imp (fun h' ↦ hE h') id
  · exact inr_mem_pendantCanon

private lemma pendantCanon_ne_univ {p m : ℕ} (hp : 3 ≤ p) {S : Finset (Fin p)}
    {E : Finset (Fin 2 → Fin p)} {b : Bool} (hE : ∀ u ∈ E, u 0 ≠ u 1)
    (hS : S.card ≤ if b then p - 2 else p - 1) :
    (pendantCanon S E b : Set ((Fin 2 → Fin p) ⊕ Fin m)) ≠ Set.univ := by
  have hex : ∃ q : Fin p, q ∉ S ∧ (b = true → q.1 ≠ 0) := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hS
    · have hlt : S.card < (Finset.univ : Finset (Fin p)).card := by simp; omega
      obtain ⟨q, _, hqS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨q, hqS, fun h ↦ Bool.noConfusion h⟩
    · let c₀ : Fin p := ⟨0, by omega⟩
      have hlt : S.card < (Finset.univ.erase c₀).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin]; omega
      obtain ⟨q, hqE, hqS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hqne : q ≠ c₀ := (Finset.mem_erase.mp hqE).1
      exact ⟨q, hqS, fun _ h0 ↦ hqne (Fin.ext h0)⟩
  obtain ⟨q, hqS, hq0⟩ := hex
  intro huniv
  have hmem : (Sum.inl (pairWord q q) : (Fin 2 → Fin p) ⊕ Fin m) ∈ pendantCanon S E b :=
    huniv ▸ Set.mem_univ _
  rw [inl_mem_pendantCanon] at hmem
  rcases hmem with h1 | h2 | ⟨hb, ht⟩
  · exact hqS h1
  · exact hE _ h2 rfl
  · exact hq0 hb (ht 0)

private lemma pendantCanon_absorb_move {p m : ℕ} (hm : m ≤ p) (S : Finset (Fin p))
    (E : Finset (Fin 2 → Fin p)) (b : Bool) (hS : S.card < p) (hE : ∀ u ∈ E, u 0 ≠ u 1)
    (w : (Fin 2 → Fin p) ⊕ Fin m) :
    ∃ (S' : Finset (Fin p)) (E' : Finset (Fin 2 → Fin p)),
      S'.card = S.card + 1 ∧ E'.card ≤ E.card + 1 ∧ (∀ u ∈ E', u 0 ≠ u 1) ∧
        pendantCanon S E b ∪ (pendantGraph p m hm).closedNeighborSet w ⊆
          pendantCanon S' E' b := by
  classical
  have hex_out : ∃ q : Fin p, q ∉ S := by
    have hlt : S.card < (Finset.univ : Finset (Fin p)).card := by simpa using hS
    obtain ⟨q, _, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨q, hq⟩
  let addCluster : Fin p → Finset (Fin p) := fun i ↦
    if i ∈ S then insert (Classical.choose hex_out) S else insert i S
  have hadd_mem : ∀ i, i ∈ addCluster i := fun i ↦ by
    dsimp [addCluster]; split_ifs with hi <;> [exact Finset.mem_insert_of_mem hi; simp]
  have hadd_sub : ∀ i, S ⊆ addCluster i := fun i ↦ by
    dsimp [addCluster]; split_ifs <;> exact Finset.subset_insert _ _
  have hadd_card : ∀ i, (addCluster i).card = S.card + 1 := fun i ↦ by
    dsimp [addCluster]; split_ifs with hi
    · exact Finset.card_insert_of_notMem (Classical.choose_spec hex_out)
    · exact Finset.card_insert_of_notMem hi
  rcases w with u | i
  · by_cases hu : u 0 = u 1
    · refine ⟨addCluster (u 0), E, hadd_card (u 0), by omega, hE,
        Set.union_subset (pendantCanon_mono (hadd_sub (u 0)) subset_rfl) fun z hz ↦ ?_⟩
      rw [mem_closedNeighborSet] at hz
      rcases z with v | j
      · rw [inl_mem_pendantCanon]
        rcases hz with hzv | hadj
        · injection hzv with hzv'; subst hzv'; exact Or.inl (hadd_mem (v 0))
        · rw [pendantGraph_adj_inl_inl] at hadj
          have hv := mem_closedNeighborSet_sierpinskiGraph_two.mp
            ((mem_closedNeighborSet _ _ _).mpr (Or.inr hadj))
          exact hv.elim (fun hv0 ↦ Or.inl (hv0 ▸ hadd_mem (u 0))) fun ⟨hne, _⟩ ↦ absurd hu hne
      · exact inr_mem_pendantCanon
    · by_cases hiS : u 0 ∈ S
      · refine ⟨addCluster (u 1), E, hadd_card (u 1), by omega, hE,
          Set.union_subset (pendantCanon_mono (hadd_sub (u 1)) subset_rfl) fun z hz ↦ ?_⟩
        rw [mem_closedNeighborSet] at hz
        rcases z with v | j
        · rw [inl_mem_pendantCanon]
          rcases hz with hzv | hadj
          · injection hzv with hzv'; subst hzv'; exact Or.inl (hadd_sub (v 1) hiS)
          · rw [pendantGraph_adj_inl_inl] at hadj
            rcases mem_closedNeighborSet_sierpinskiGraph_two.mp
                ((mem_closedNeighborSet _ _ _).mpr (Or.inr hadj)) with hv0 | ⟨_, rfl⟩
            · exact Or.inl (hv0 ▸ hadd_sub (u 1) hiS)
            · exact Or.inl (hadd_mem (u 1))
        · exact inr_mem_pendantCanon
      · refine ⟨insert (u 0) S, insert (pairWord (u 1) (u 0)) E,
          Finset.card_insert_of_notMem hiS, Finset.card_insert_le _ _,
          fun v hv ↦ ?_,
          Set.union_subset (pendantCanon_mono (Finset.subset_insert _ _) (Finset.subset_insert _ _))
            fun z hz ↦ ?_⟩
        · rcases Finset.mem_insert.mp hv with rfl | hvE
          · exact Ne.symm hu
          · exact hE v hvE
        · rw [mem_closedNeighborSet] at hz
          rcases z with v | j
          · rw [inl_mem_pendantCanon]
            rcases hz with hzv | hadj
            · injection hzv with hzv'; subst hzv'; exact Or.inl (Finset.mem_insert_self _ _)
            · rw [pendantGraph_adj_inl_inl] at hadj
              rcases mem_closedNeighborSet_sierpinskiGraph_two.mp
                  ((mem_closedNeighborSet _ _ _).mpr (Or.inr hadj)) with hv0 | ⟨_, rfl⟩
              · exact Or.inl (hv0 ▸ Finset.mem_insert_self _ _)
              · exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
          · exact inr_mem_pendantCanon
  · let i' : Fin p := ⟨i.1, Nat.lt_of_lt_of_le i.isLt hm⟩
    refine ⟨addCluster i', E, hadd_card i', by omega, hE,
      Set.union_subset (pendantCanon_mono (hadd_sub i') subset_rfl) fun z hz ↦ ?_⟩
    rw [mem_closedNeighborSet] at hz
    rcases z with v | j
    · rw [inl_mem_pendantCanon]
      rcases hz with hzv | hadj
      · cases hzv
      · rw [pendantGraph_adj_inr_inl] at hadj; subst hadj
        exact Or.inl (by simpa using hadd_mem i')
    · exact inr_mem_pendantCanon

private lemma card_univ_sdiff_fin {p : ℕ} (S : Finset (Fin p)) :
    (Finset.univ \ S).card = p - S.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private lemma pendantCanon_staller_move {p m : ℕ} (hm : m ≤ p) (S : Finset (Fin p))
    (E : Finset (Fin 2 → Fin p)) (b : Bool) (hS1 : 1 ≤ S.card) (hSp : S.card ≤ p - 2)
    (hEcard : E.card ≤ 2 * S.card - 1) (hE : ∀ u ∈ E, u 0 ≠ u 1) :
    ∃ (v : (Fin 2 → Fin p) ⊕ Fin m) (E' : Finset (Fin 2 → Fin p)),
      ¬ (pendantGraph p m hm).closedNeighborSet v ⊆ pendantCanon S E b ∧
        E'.card ≤ 2 * S.card ∧ (∀ u ∈ E', u 0 ≠ u 1) ∧
        pendantCanon S E b ∪ (pendantGraph p m hm).closedNeighborSet v ⊆
          pendantCanon S E' b := by
  classical
  let emb : Fin p × Fin p ↪ (Fin 2 → Fin p) :=
    ⟨fun x ↦ pairWord x.2 x.1, fun x y h ↦ by
      obtain ⟨h2, h1⟩ := pairWord_inj.mp h; exact Prod.ext h1 h2⟩
  let cross : Finset (Fin 2 → Fin p) := (S ×ˢ (Finset.univ \ S)).map emb
  have hlt : E.card < cross.card := by
    rw [Finset.card_map, Finset.card_product, card_univ_sdiff_fin]
    have hmul : 2 * S.card ≤ S.card * (p - S.card) := by
      calc 2 * S.card = S.card * 2 := Nat.mul_comm _ _
        _ ≤ S.card * (p - S.card) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨w, hw_cross, hwE⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨⟨i, q⟩, hiq, rfl⟩ := Finset.mem_map.mp hw_cross
  obtain ⟨hiS, hq_sdiff⟩ := Finset.mem_product.mp hiq
  have hqS : q ∉ S := (Finset.mem_sdiff.mp hq_sdiff).2
  have hiq_ne : i ≠ q := fun h ↦ hqS (h ▸ hiS)
  refine ⟨Sum.inl (pairWord i q), insert (pairWord q i) E, ?_, ?_, ?_, ?_⟩
  · intro hsub
    have hadj : (pendantGraph p m hm).Adj (Sum.inl (pairWord i q)) (Sum.inl (pairWord q i)) := by
      rw [pendantGraph_adj_inl_inl, sierpinskiGraph_two_adj_iff]
      exact Or.inr ⟨hiq_ne, rfl, rfl⟩
    have hmem := hsub ((mem_closedNeighborSet _ _ _).mpr (Or.inr hadj))
    rw [inl_mem_pendantCanon] at hmem
    rcases hmem with h1 | h2 | ⟨_, ht⟩
    · exact hqS h1
    · exact hwE h2
    · exact hiq_ne (Fin.ext ((ht 1).trans (ht 0).symm))
  · have hins := Finset.card_insert_le (pairWord q i) E; omega
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huE
    · exact hiq_ne.symm
    · exact hE u huE
  · refine Set.union_subset (pendantCanon_mono subset_rfl (Finset.subset_insert _ _)) fun z hz ↦ ?_
    rw [mem_closedNeighborSet] at hz
    rcases z with u | j
    · rw [inl_mem_pendantCanon]
      rcases hz with hzu | hadj
      · injection hzu with hzu'; subst hzu'; exact Or.inl hiS
      · rw [pendantGraph_adj_inl_inl] at hadj
        rcases mem_closedNeighborSet_sierpinskiGraph_two.mp
            ((mem_closedNeighborSet _ _ _).mpr (Or.inr hadj)) with hv0 | ⟨_, rfl⟩
        · exact Or.inl (by simpa [hv0] using hiS)
        · exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
    · exact inr_mem_pendantCanon

private lemma pendantCanon_gameDomination_ge {p m : ℕ} (hp : 3 ≤ p) (hm : m ≤ p) (b : Bool) :
    ∀ k : ℕ, k ≤ p - 2 → ∀ (S : Finset (Fin p)) (E : Finset (Fin 2 → Fin p)),
      S.card = p - 2 - k → E.card ≤ 2 * (p - 2 - k) → (∀ u ∈ E, u 0 ≠ u 1) →
      (if b then 2 * k + 1 else 2 * k + 2) ≤
        (pendantGraph p m hm).gameDominationNumberFrom (pendantCanon S E b) := by
  intro k; induction k with
  | zero =>
    intro _ S E hSc _ hE
    have hne : (pendantCanon S E b : Set ((Fin 2 → Fin p) ⊕ Fin m)) ≠ Set.univ :=
      pendantCanon_ne_univ hp hE (by cases b <;> simp <;> omega)
    cases b
    · refine le_gameDominationNumberFrom_of_forall hne fun w _ ↦ ?_
      obtain ⟨S', E', hS'c, _, hE', hsub⟩ :=
        pendantCanon_absorb_move hm S E false (by omega) hE w
      have hne' : (pendantCanon S' E' false : Set ((Fin 2 → Fin p) ⊕ Fin m)) ≠ Set.univ :=
        pendantCanon_ne_univ hp hE' (by simp; omega)
      have hpos : 1 ≤ (pendantGraph p m hm).stallerGameDominationNumberFrom
          (pendantCanon S' E' false) :=
        Nat.pos_of_ne_zero (mt ((pendantGraph p m hm
          ).stallerGameDominationNumberFrom_eq_zero_iff _).mp hne')
      have hanti := stallerGameDominationNumberFrom_anti (G := pendantGraph p m hm) hsub
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hpos : 1 ≤ (pendantGraph p m hm).gameDominationNumberFrom (pendantCanon S E true) :=
        Nat.pos_of_ne_zero
          (mt ((pendantGraph p m hm).gameDominationNumberFrom_eq_zero_iff _).mp hne)
      simpa using hpos
  | succ k ih =>
    intro hk S E hSc hEc hE
    have hne : (pendantCanon S E b : Set ((Fin 2 → Fin p) ⊕ Fin m)) ≠ Set.univ :=
      pendantCanon_ne_univ hp hE (by cases b <;> simp <;> omega)
    refine le_gameDominationNumberFrom_of_forall hne fun w _ ↦ ?_
    obtain ⟨S', E', hS'c, hE'c, hE', hsub₁⟩ :=
      pendantCanon_absorb_move hm S E b (by omega) hE w
    obtain ⟨v, E'', hv, hE''c, hE'', hsub₂⟩ :=
      pendantCanon_staller_move hm S' E' b (by omega) (by omega) (by omega) hE'
    have hih := ih (by omega) S' E'' (by omega) (by omega) hE''
    have hanti₂ := gameDominationNumberFrom_anti (G := pendantGraph p m hm) hsub₂
    have hstepS := one_add_gameDominationNumberFrom_le (G := pendantGraph p m hm) hv
    have hanti₁ := stallerGameDominationNumberFrom_anti (G := pendantGraph p m hm) hsub₁
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hih ⊢ <;> omega

private lemma gameDomination_pendantGraph_ge {p m : ℕ} (hp : 3 ≤ p) (hm : m ≤ p) :
    2 * p - 2 ≤ (pendantGraph p m hm).gameDominationNumberFrom (Set.range Sum.inr) := by
  have h0 := pendantCanon_gameDomination_ge (m := m) hp hm false (p - 2) le_rfl ∅ ∅
    (by simp) (by simp) (by simp)
  have heq : (pendantCanon ∅ ∅ false : Set ((Fin 2 → Fin p) ⊕ Fin m)) = Set.range Sum.inr := by
    ext (u | i) <;> simp
  rw [heq] at h0
  simp only [Bool.false_eq_true, ↓reduceIte] at h0
  omega

private lemma stallerGameDomination_pendantGraph_ge {p m : ℕ} (hp : 3 ≤ p) (hm1 : 1 ≤ m)
    (hm : m ≤ p) :
    2 * p - 2 ≤ (pendantGraph p m hm).stallerGameDominationNumberFrom (Set.range Sum.inr) := by
  let i₀ : Fin m := ⟨0, hm1⟩
  let c₀ : Fin p := ⟨0, by omega⟩
  have hadj0 : (pendantGraph p m hm).Adj (Sum.inr i₀) (Sum.inl (sierpinskiExtreme p 2 c₀)) := by
    rw [pendantGraph_adj_inr_inl]
  have hleg : ¬ (pendantGraph p m hm).closedNeighborSet (Sum.inr i₀) ⊆ Set.range Sum.inr :=
    fun hsub ↦ by rcases hsub ((mem_closedNeighborSet _ _ _).mpr (Or.inr hadj0)) with ⟨j, ⟨⟩⟩
  have hstep := one_add_gameDominationNumberFrom_le (G := pendantGraph p m hm) hleg
  have hsub : Set.range Sum.inr ∪ (pendantGraph p m hm).closedNeighborSet (Sum.inr i₀) ⊆
      pendantCanon ∅ ∅ true := by
    refine Set.union_subset (by rintro _ ⟨j, rfl⟩; exact inr_mem_pendantCanon) fun z hz ↦ ?_
    rw [mem_closedNeighborSet] at hz
    rcases z with u | j
    · rw [inl_mem_pendantCanon]
      rcases hz with hzu | hadj
      · cases hzu
      · rw [pendantGraph_adj_inr_inl] at hadj; subst hadj
        exact Or.inr (Or.inr ⟨rfl, fun t ↦ by rw [sierpinskiExtreme_apply]⟩)
    · exact inr_mem_pendantCanon
  have hanti := gameDominationNumberFrom_anti (G := pendantGraph p m hm) hsub
  have h0 := pendantCanon_gameDomination_ge (m := m) hp hm true (p - 2) le_rfl ∅ ∅
    (by simp) (by simp) (by simp)
  simp only [↓reduceIte] at h0
  omega

/-- For $p \ge 3$, the Dominator-start Staller-pass domination game on $\Gamma_p \mid X_p$ finishes
in at most $2p - 2$ moves. -/
theorem stallerPassGameDominationNumberFrom_sierpinskiGamma_le {p : ℕ} (hp : 3 ≤ p) :
    (sierpinskiGamma p).stallerPassGameDominationNumberFrom (sierpinskiGammaPendants p) ≤
      2 * p - 2 := by
  refine ((sierpinskiGamma p
    ).stallerPassGameDominationNumberFrom_le_stallerPassStallerGameDominationNumberFrom _).trans ?_
  rw [sierpinskiGamma_eq_pendantGraph, sierpinskiGammaPendants_def]
  exact stallerPassStaller_pendantGraph_le hp le_rfl

/-- For $p \ge 3$, the Staller-start Staller-pass domination game on $\Gamma_p \mid X_p$ finishes
in at most $2p - 2$ moves. -/
theorem stallerPassStallerGameDominationNumberFrom_sierpinskiGamma_le {p : ℕ} (hp : 3 ≤ p) :
    (sierpinskiGamma p).stallerPassStallerGameDominationNumberFrom (sierpinskiGammaPendants p) ≤
      2 * p - 2 := by
  rw [sierpinskiGamma_eq_pendantGraph, sierpinskiGammaPendants_def]
  exact stallerPassStaller_pendantGraph_le hp le_rfl

/-- For $p \ge 3$, the Dominator-start Staller-pass domination game on $\Gamma_p^- \mid X_p^-$
finishes in at most $2p - 2$ moves. -/
theorem stallerPassGameDominationNumberFrom_sierpinskiGammaMinus_le {p : ℕ} (hp : 3 ≤ p) :
    (sierpinskiGammaMinus p).stallerPassGameDominationNumberFrom
        (sierpinskiGammaMinusPendants p) ≤ 2 * p - 2 := by
  refine ((sierpinskiGammaMinus p
    ).stallerPassGameDominationNumberFrom_le_stallerPassStallerGameDominationNumberFrom _).trans ?_
  rw [sierpinskiGammaMinus_eq_pendantGraph, sierpinskiGammaMinusPendants_def]
  exact stallerPassStaller_pendantGraph_le hp (Nat.sub_le p 1)

/-- For $p \ge 3$, the Staller-start Staller-pass domination game on $\Gamma_p^- \mid X_p^-$
finishes in at most $2p - 2$ moves. -/
theorem stallerPassStallerGameDominationNumberFrom_sierpinskiGammaMinus_le {p : ℕ} (hp : 3 ≤ p) :
    (sierpinskiGammaMinus p).stallerPassStallerGameDominationNumberFrom
        (sierpinskiGammaMinusPendants p) ≤ 2 * p - 2 := by
  rw [sierpinskiGammaMinus_eq_pendantGraph, sierpinskiGammaMinusPendants_def]
  exact stallerPassStaller_pendantGraph_le hp (Nat.sub_le p 1)

/-- For $p \ge 3$, $\gamma_{\mathrm{g}}(\Gamma_p \mid X_p) = 2p - 2$. -/
theorem gameDominationNumberFrom_sierpinskiGamma {p : ℕ} (hp : 3 ≤ p) :
    (sierpinskiGamma p).gameDominationNumberFrom (sierpinskiGammaPendants p) = 2 * p - 2 := by
  refine le_antisymm ?_ ?_
  · exact ((sierpinskiGamma p
      ).gameDominationNumberFrom_le_stallerPassGameDominationNumberFrom _).trans
      (stallerPassGameDominationNumberFrom_sierpinskiGamma_le hp)
  · rw [sierpinskiGamma_eq_pendantGraph, sierpinskiGammaPendants_def]
    exact gameDomination_pendantGraph_ge hp le_rfl

/-- For $p \ge 3$, $\gamma_{\mathrm{g}}'(\Gamma_p \mid X_p) = 2p - 2$. -/
theorem stallerGameDominationNumberFrom_sierpinskiGamma {p : ℕ} (hp : 3 ≤ p) :
    (sierpinskiGamma p).stallerGameDominationNumberFrom (sierpinskiGammaPendants p) =
      2 * p - 2 := by
  refine le_antisymm ?_ ?_
  · exact ((sierpinskiGamma p
      ).stallerGameDominationNumberFrom_le_stallerPassStallerGameDominationNumberFrom _).trans
      (stallerPassStallerGameDominationNumberFrom_sierpinskiGamma_le hp)
  · rw [sierpinskiGamma_eq_pendantGraph, sierpinskiGammaPendants_def]
    exact stallerGameDomination_pendantGraph_ge hp (by omega) le_rfl

/-- For $p \ge 3$, $\gamma_{\mathrm{g}}(\Gamma_p^- \mid X_p^-) = 2p - 2$. -/
theorem gameDominationNumberFrom_sierpinskiGammaMinus {p : ℕ} (hp : 3 ≤ p) :
    (sierpinskiGammaMinus p).gameDominationNumberFrom (sierpinskiGammaMinusPendants p) =
      2 * p - 2 := by
  refine le_antisymm ?_ ?_
  · exact ((sierpinskiGammaMinus p
      ).gameDominationNumberFrom_le_stallerPassGameDominationNumberFrom _).trans
      (stallerPassGameDominationNumberFrom_sierpinskiGammaMinus_le hp)
  · rw [sierpinskiGammaMinus_eq_pendantGraph, sierpinskiGammaMinusPendants_def]
    exact gameDomination_pendantGraph_ge hp (Nat.sub_le p 1)

/-- For $p \ge 3$, $\gamma_{\mathrm{g}}'(\Gamma_p^- \mid X_p^-) = 2p - 2$. -/
theorem stallerGameDominationNumberFrom_sierpinskiGammaMinus {p : ℕ} (hp : 3 ≤ p) :
    (sierpinskiGammaMinus p).stallerGameDominationNumberFrom
        (sierpinskiGammaMinusPendants p) = 2 * p - 2 := by
  refine le_antisymm ?_ ?_
  · exact ((sierpinskiGammaMinus p
      ).stallerGameDominationNumberFrom_le_stallerPassStallerGameDominationNumberFrom _).trans
      (stallerPassStallerGameDominationNumberFrom_sierpinskiGammaMinus_le hp)
  · rw [sierpinskiGammaMinus_eq_pendantGraph, sierpinskiGammaMinusPendants_def]
    exact stallerGameDomination_pendantGraph_ge hp (by omega) (Nat.sub_le p 1)

end PendantGames

end Papers.arxiv_2608_21225
