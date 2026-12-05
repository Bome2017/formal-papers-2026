module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Budden, Adam Gregory, "Weakened
   Gallai-Ramsey Numbers for Books", arXiv:2608.12673, https://arxiv.org/abs/2608.12673.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.BookRamsey
public import PaperLib.Combinatorics.Ramsey.WeakenedGallaiRamsey

import Mathlib.Tactic.Ring

/-!
# Critical Gallai Colorings and Exponential Lower Bound for `gr^t(B_n)` (`2 ≤ n ≤ 5`)

This module defines the ZMMWY capacity function `zmmwyCap`, establishes its exponential growth and
monotone arithmetic inequalities, and constructs the iterated `2`-block / `paleyFive` blowup
critical Gallai `t`-colorings avoiding monochromatic `B_n` for `2 ≤ n ≤ 5`.

## Main declarations

Inside `namespace Papers.arxiv_2608_12673`:
- `zmmwyCap`, `zmmwyCap_def`, `zmmwyCap_two`, `zmmwyCap_three`, `zmmwyCap_add_two`:
  capacity function `(R - 1) * 5^((k - 2) / 2)` (even `k`) or `2 * (R - 1) * 5^((k - 3) / 2)`
  (odd `k ≥ 3`).
- `two_mul_zmmwyCap_le`, `zmmwyCap_le_of_le`, `two_mul_mul_pred_add_one_le_zmmwyCap`,
  `mul_pred_le_zmmwyCap`, `add_four_mul_pred_le_zmmwyCap`: capacity arithmetic lemmas.
- `exists_critical_gallaiColoring`: critical Gallai `t`-coloring on `zmmwyCap (r(B_n, B_n)) t`
  vertices avoiding monochromatic `B_n` (`2 ≤ n ≤ 5`, `2 ≤ t`).

## Source correspondence & errata

Supports Theorem `\cite{ZMMWY}` (Section 1, lines 138–141) of `arXiv:2608.12673`
(`Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`). Errata: none.
-/

public section

namespace Papers.arxiv_2608_12673

open SimpleGraph

/-- The critical-vertex capacity `(R - 1) * 5^((k - 2)/2)` for even `k` and
`2 * (R - 1) * 5^((k - 3)/2)` for odd `k ≥ 3`. -/
def zmmwyCap (R k : ℕ) : ℕ :=
  if Even k then (R - 1) * 5 ^ ((k - 2) / 2)
  else 2 * (R - 1) * 5 ^ ((k - 3) / 2)

/-- Definitional equation for `zmmwyCap`. -/
lemma zmmwyCap_def (R k : ℕ) :
    zmmwyCap R k =
      if Even k then (R - 1) * 5 ^ ((k - 2) / 2)
      else 2 * (R - 1) * 5 ^ ((k - 3) / 2) := by rfl

/-- Evaluation `zmmwyCap R 2 = R - 1`. -/
@[simp]
theorem zmmwyCap_two (R : ℕ) : zmmwyCap R 2 = R - 1 := by
  simp [zmmwyCap]

/-- Evaluation `zmmwyCap R 3 = 2 * (R - 1)`. -/
@[simp]
theorem zmmwyCap_three (R : ℕ) : zmmwyCap R 3 = 2 * (R - 1) := by
  have h3 : ¬ Even 3 := by decide
  simp [zmmwyCap, h3]

/-- Recurrence `zmmwyCap R (k + 2) = 5 * zmmwyCap R k` for `2 ≤ k`. -/
theorem zmmwyCap_add_two {R k : ℕ} (hk : 2 ≤ k) :
    zmmwyCap R (k + 2) = 5 * zmmwyCap R k := by
  by_cases hev : Even k
  · have hev2 : Even (k + 2) := Nat.even_add.mpr (by simp [hev])
    have hd : (k + 2 - 2) / 2 = (k - 2) / 2 + 1 := by omega
    simp only [zmmwyCap, hev, hev2, ↓reduceIte, hd, pow_succ]
    ring
  · have hev2 : ¬ Even (k + 2) := fun h ↦ hev ((Nat.even_add.mp h).mpr (by decide))
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk2 : k = 2 := by omega
      subst hk2; exact hev (by decide)
    have hd : (k + 2 - 3) / 2 = (k - 3) / 2 + 1 := by omega
    simp only [zmmwyCap, hev, hev2, ↓reduceIte, hd, pow_succ]
    ring

/-- Doubling bound `2 * zmmwyCap R k ≤ zmmwyCap R (k + 1)` for `2 ≤ k`. -/
theorem two_mul_zmmwyCap_le {R : ℕ} :
    ∀ k : ℕ, 2 ≤ k → 2 * zmmwyCap R k ≤ zmmwyCap R (k + 1)
  | 0, hk => absurd hk (by decide)
  | 1, hk => absurd hk (by decide)
  | 2, _ => by rw [zmmwyCap_two, zmmwyCap_three]
  | 3, _ => by
    have h4 : zmmwyCap R 4 = 5 * (R - 1) := by
      simpa [zmmwyCap_two] using zmmwyCap_add_two (R := R) (k := 2) le_rfl
    rw [zmmwyCap_three, h4]; omega
  | k + 4, _ => by
    have hk2 : 2 ≤ k + 2 := by omega
    rw [show k + 4 = (k + 2) + 2 by omega, zmmwyCap_add_two hk2,
      show k + 2 + 2 + 1 = (k + 3) + 2 by omega, zmmwyCap_add_two (by omega : 2 ≤ k + 3)]
    have ih := two_mul_zmmwyCap_le (R := R) (k + 2) hk2
    rw [show k + 2 + 1 = k + 3 by omega] at ih
    omega

/-- Monotonicity of `zmmwyCap` in the number of colors for `2 ≤ a ≤ b`. -/
theorem zmmwyCap_le_of_le {R a : ℕ} (ha : 2 ≤ a) :
    ∀ b : ℕ, a ≤ b → zmmwyCap R a ≤ zmmwyCap R b
  | 0, hab => absurd (ha.trans hab) (by decide)
  | b + 1, hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have ih := zmmwyCap_le_of_le (R := R) ha b (by omega)
      have hstep := two_mul_zmmwyCap_le (R := R) b (by omega)
      omega

/-- Linear-in-colors lower bound `2 * k * (n - 1) + 1 ≤ zmmwyCap R k` for `3 ≤ k`. -/
theorem two_mul_mul_pred_add_one_le_zmmwyCap {n R : ℕ} (hn : 1 ≤ n) (hR : 4 * n ≤ R - 1) :
    ∀ k : ℕ, 3 ≤ k → 2 * k * (n - 1) + 1 ≤ zmmwyCap R k
  | 0, hk => absurd hk (by decide)
  | 1, hk => absurd hk (by decide)
  | 2, hk => absurd hk (by decide)
  | 3, _ => by
    rw [zmmwyCap_three]
    have h6 : 2 * 3 * (n - 1) + 1 ≤ 6 * n := by
      have : 6 * (n - 1) + 1 ≤ 6 * n := by omega
      simpa [Nat.mul_assoc] using this
    omega
  | 4, _ => by
    have h4 : zmmwyCap R 4 = 5 * (R - 1) := by
      simpa [zmmwyCap_two] using zmmwyCap_add_two (R := R) (k := 2) le_rfl
    rw [h4]
    have h8 : 2 * 4 * (n - 1) + 1 ≤ 8 * n := by
      have : 8 * (n - 1) + 1 ≤ 8 * n := by omega
      simpa [Nat.mul_assoc] using this
    omega
  | k + 5, _ => by
    have hk3 : 3 ≤ k + 3 := by omega
    rw [show k + 5 = (k + 3) + 2 by omega, zmmwyCap_add_two (by omega : 2 ≤ k + 3)]
    have ih := two_mul_mul_pred_add_one_le_zmmwyCap hn hR (k + 3) hk3
    have hmul : 2 * (k + 3 + 2) * (n - 1) ≤ 10 * (k + 3) * (n - 1) :=
      Nat.mul_le_mul_right (n - 1) (by omega)
    have h5 : 5 * (2 * (k + 3) * (n - 1) + 1) = 10 * (k + 3) * (n - 1) + 5 := by ring
    omega

/-- Bound `k * (n - 1) ≤ zmmwyCap R k` for `2 ≤ k`. -/
theorem mul_pred_le_zmmwyCap {n R k : ℕ} (hn : 1 ≤ n) (hR : 4 * n ≤ R - 1) (hk : 2 ≤ k) :
    k * (n - 1) ≤ zmmwyCap R k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [zmmwyCap_two]
    have h2 : 2 * (n - 1) ≤ 2 * n := by omega
    omega
  · have hle : k * (n - 1) ≤ 2 * k * (n - 1) + 1 := by
      have : k * (n - 1) ≤ (2 * k) * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
      omega
    exact hle.trans (two_mul_mul_pred_add_one_le_zmmwyCap hn hR k hlt)

/-- Bound `(k + 4) * (n - 1) ≤ zmmwyCap R k` for `3 ≤ k`. -/
theorem add_four_mul_pred_le_zmmwyCap {n R k : ℕ} (hn : 1 ≤ n) (hR : 4 * n ≤ R - 1)
    (hk : 3 ≤ k) : (k + 4) * (n - 1) ≤ zmmwyCap R k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [zmmwyCap_three]
    have h7 : (3 + 4) * (n - 1) ≤ 7 * n := by omega
    omega
  · have hle : (k + 4) * (n - 1) ≤ 2 * k * (n - 1) + 1 := by
      have : (k + 4) * (n - 1) ≤ (2 * k) * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
      omega
    exact hle.trans (two_mul_mul_pred_add_one_le_zmmwyCap hn hR k hk)

private lemma bookGraph_one_isContained {n : ℕ} (hn : 1 ≤ n) : bookGraph 1 ⊑ bookGraph n := by
  refine ⟨⟨⟨fun | .inl i => .inl i | .inr _ => .inr ⟨0, hn⟩, ?_⟩, ?_⟩⟩
  · rintro (i₁ | j₁) (i₂ | j₂) h
    · simpa only [bookGraph_adj_inl] using h
    · exact bookGraph_adj_inl_inr _ _
    · exact bookGraph_adj_inr_inl _ _
    · exact False.elim (bookGraph_adj_inr.mp h)
  · rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · fin_cases j₁; fin_cases j₂; rfl

private lemma bookGraph_free_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hfree : (bookGraph 1).Free H) (φ : G →g H) {n : ℕ} (hn : 1 ≤ n) :
    (bookGraph n).Free G := by
  rintro ⟨g⟩
  obtain ⟨b₁⟩ := bookGraph_one_isContained hn
  let f : (⊤ : SimpleGraph (Fin 3)) →g H :=
    φ.comp (g.toHom.comp (b₁.toHom.comp bookGraphOneIsoTopThree.symm.toHom))
  have hinj : Function.Injective f := fun a b hab ↦ by
    by_contra hne
    exact H.ne_of_adj (f.map_adj hne) hab
  exact hfree (bookGraphOneIsoTopThree.isContained.trans ⟨⟨f, hinj⟩⟩)

private lemma top_get_congr_local {U κ : Type*} (C : TopEdgeLabeling U κ) {a₁ a₂ b₁ b₂ : U}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    C.get a₁ b₁ h₁ = C.get a₂ b₂ h₂ := by subst ha hb; rfl

private lemma critical_pullback_equiv {V W : Type*} {t n : ℕ} (e : W ≃ V)
    (C : TopEdgeLabeling V (Fin t)) (hG : C.IsGallaiColoring)
    (hF : ∀ c : Fin t, (bookGraph n).Free (C.labelGraph c)) :
    ∃ C' : TopEdgeLabeling W (Fin t),
      C'.IsGallaiColoring ∧ ∀ c : Fin t, (bookGraph n).Free (C'.labelGraph c) := by
  refine ⟨C.pullback e.toEmbedding, hG.pullback _, fun c hc ↦ ?_⟩
  let g : Copy ((C.pullback e.toEmbedding).labelGraph c) (C.labelGraph c) :=
    ⟨⟨e, fun {u v} huv ↦ by
      obtain ⟨hne, hc'⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
      exact (TopEdgeLabeling.labelGraph_adj (e u) (e v)).mpr ⟨e.injective.ne hne, hc'⟩⟩,
      e.injective⟩
  exact hF c (hc.trans g.isContained)

private def blowupProdColoring {k m t₀ t : ℕ} (ht : t₀ ≤ t)
    (C₀ : TopEdgeLabeling (Fin m) (Fin t₀)) (B : TopEdgeLabeling (Fin k) (Fin 2))
    (c₀ c₁ : Fin t) : TopEdgeLabeling (Fin k × Fin m) (Fin t) :=
  EdgeLabeling.mk
    (fun u v huv ↦
      if h : u.1 = v.1 then
        Fin.castLE ht (C₀.get u.2 v.2 (fun h2 ↦ huv (Prod.ext h h2)))
      else if B.get u.1 v.1 h = 0 then c₀ else c₁)
    (fun u v huv ↦ by
      by_cases h : u.1 = v.1
      · have h' : v.1 = u.1 := h.symm
        conv_lhs => simp only [h', ↓reduceDIte]
        conv_rhs => simp only [h, ↓reduceDIte]
        congr 1
        exact (EdgeLabeling.get_comm (C := C₀) v.2 u.2 (fun h2 ↦ huv (Prod.ext h h2))).symm
      · have h' : v.1 ≠ u.1 := fun heq ↦ h heq.symm
        conv_lhs => simp only [h', ↓reduceDIte]
        conv_rhs => simp only [h, ↓reduceDIte]
        rw [EdgeLabeling.get_comm (C := B) u.1 v.1 h'])

private lemma blowupProdColoring_get_same {k m t₀ t : ℕ} (ht : t₀ ≤ t)
    (C₀ : TopEdgeLabeling (Fin m) (Fin t₀)) (B : TopEdgeLabeling (Fin k) (Fin 2))
    (c₀ c₁ : Fin t) {u v : Fin k × Fin m} (huv : u ≠ v) (h : u.1 = v.1) :
    (blowupProdColoring ht C₀ B c₀ c₁).get u v huv =
      Fin.castLE ht (C₀.get u.2 v.2 (fun h2 ↦ huv (Prod.ext h h2))) := by
  simp only [blowupProdColoring, EdgeLabeling.get_mk, h, ↓reduceDIte]

private lemma blowupProdColoring_get_diff {k m t₀ t : ℕ} (ht : t₀ ≤ t)
    (C₀ : TopEdgeLabeling (Fin m) (Fin t₀)) (B : TopEdgeLabeling (Fin k) (Fin 2))
    (c₀ c₁ : Fin t) {u v : Fin k × Fin m} (huv : u ≠ v) (h : u.1 ≠ v.1) :
    (blowupProdColoring ht C₀ B c₀ c₁).get u v huv =
      if B.get u.1 v.1 h = 0 then c₀ else c₁ := by
  simp only [blowupProdColoring, EdgeLabeling.get_mk, h, ↓reduceDIte]

private lemma isGallaiColoring_blowupProdColoring {k m t₀ t : ℕ} (ht : t₀ ≤ t)
    {C₀ : TopEdgeLabeling (Fin m) (Fin t₀)} (hC₀ : C₀.IsGallaiColoring)
    (B : TopEdgeLabeling (Fin k) (Fin 2)) (c₀ c₁ : Fin t) :
    (blowupProdColoring ht C₀ B c₀ c₁).IsGallaiColoring := by
  rw [TopEdgeLabeling.isGallaiColoring_iff]
  intro x y z hxy hyz hzx
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : y.1 = z.1
  · have h3 : z.1 = x.1 := (h1.trans h2).symm
    rw [blowupProdColoring_get_same _ _ _ _ _ hxy h1,
      blowupProdColoring_get_same _ _ _ _ _ hyz h2,
      blowupProdColoring_get_same _ _ _ _ _ hzx h3]
    have hx2y : x.2 ≠ y.2 := fun h ↦ hxy (Prod.ext h1 h)
    have hy2z : y.2 ≠ z.2 := fun h ↦ hyz (Prod.ext h2 h)
    have hz2x : z.2 ≠ x.2 := fun h ↦ hzx (Prod.ext h3 h)
    rcases TopEdgeLabeling.isGallaiColoring_iff.mp hC₀ hx2y hy2z hz2x with e | e | e
    · exact Or.inl (congrArg (Fin.castLE _) e)
    · exact Or.inr (Or.inl (congrArg (Fin.castLE _) e))
    · exact Or.inr (Or.inr (congrArg (Fin.castLE _) e))
  · have h3 : z.1 ≠ x.1 := fun h ↦ h2 (h1.symm.trans h.symm)
    refine Or.inr (Or.inl ?_)
    rw [blowupProdColoring_get_diff _ _ _ _ _ hyz h2,
      blowupProdColoring_get_diff _ _ _ _ _ hzx h3,
      EdgeLabeling.get_comm (C := B) x.1 z.1 h3,
      top_get_congr_local B h2 h3.symm h1.symm rfl]
  · have h3 : z.1 ≠ x.1 := fun h ↦ h1 (h.symm.trans h2.symm)
    refine Or.inr (Or.inr ?_)
    rw [blowupProdColoring_get_diff _ _ _ _ _ hzx h3,
      blowupProdColoring_get_diff _ _ _ _ _ hxy h1,
      EdgeLabeling.get_comm (C := B) x.1 z.1 h3,
      top_get_congr_local B h3.symm h1 rfl h2.symm]
  · by_cases h3 : z.1 = x.1
    · refine Or.inl ?_
      rw [blowupProdColoring_get_diff _ _ _ _ _ hxy h1,
        blowupProdColoring_get_diff _ _ _ _ _ hyz h2,
        EdgeLabeling.get_comm (C := B) z.1 y.1 h2,
        top_get_congr_local B h1 (Ne.symm h2) h3.symm rfl]
    · rw [blowupProdColoring_get_diff _ _ _ _ _ hxy h1,
        blowupProdColoring_get_diff _ _ _ _ _ hyz h2,
        blowupProdColoring_get_diff _ _ _ _ _ hzx h3]
      split_ifs <;> simp

private lemma bookFree_blowupProdColoring_lt {k m t₀ t n : ℕ} (ht : t₀ ≤ t)
    (C₀ : TopEdgeLabeling (Fin m) (Fin t₀)) (B : TopEdgeLabeling (Fin k) (Fin 2))
    (c₀ c₁ : Fin t) (hc₀ : t₀ ≤ c₀.1) (hc₁ : t₀ ≤ c₁.1)
    (hfree₀ : ∀ c : Fin t₀, (bookGraph n).Free (C₀.labelGraph c))
    {c : Fin t} (hc : c.1 < t₀) :
    (bookGraph n).Free ((blowupProdColoring ht C₀ B c₀ c₁).labelGraph c) := by
  rintro ⟨g⟩
  have hne0 : c ≠ c₀ := fun h ↦ by subst h; omega
  have hne1 : c ≠ c₁ := fun h ↦ by subst h; omega
  let i₀ : Fin k := (g (.inl 0)).1
  have hsame : ∀ u v : Fin 2 ⊕ Fin n, (bookGraph n).Adj u v → (g u).1 = (g v).1 := by
    intro u v huv
    obtain ⟨hne, hcol⟩ := (TopEdgeLabeling.labelGraph_adj (g u) (g v)).mp (g.toHom.map_adj huv)
    by_contra hblk
    rw [blowupProdColoring_get_diff ht C₀ B c₀ c₁ hne hblk] at hcol
    split_ifs at hcol
    · exact hne0 hcol.symm
    · exact hne1 hcol.symm
  have hall : ∀ v : Fin 2 ⊕ Fin n, (g v).1 = i₀ := by
    rintro (i | j)
    · fin_cases i
      · rfl
      · exact (hsame (.inl 0) (.inl 1) (bookGraph_adj_inl.mpr (by decide))).symm
    · exact (hsame (.inl 0) (.inr j) (bookGraph_adj_inl_inr 0 j)).symm
  let c' : Fin t₀ := ⟨c.1, hc⟩
  refine hfree₀ c' ⟨⟨⟨fun v ↦ (g v).2, ?_⟩, ?_⟩⟩
  · intro u v huv
    obtain ⟨hne, hcol⟩ := (TopEdgeLabeling.labelGraph_adj (g u) (g v)).mp (g.toHom.map_adj huv)
    have hb : (g u).1 = (g v).1 := (hall u).trans (hall v).symm
    have h2 : (g u).2 ≠ (g v).2 := fun h ↦ hne (Prod.ext hb h)
    refine (TopEdgeLabeling.labelGraph_adj (g u).2 (g v).2).mpr ⟨h2, ?_⟩
    rw [blowupProdColoring_get_same ht C₀ B c₀ c₁ hne hb] at hcol
    exact Fin.ext (by simpa [c'] using congrArg Fin.val hcol)
  · intro u v h2
    exact g.injective (Prod.ext ((hall u).trans (hall v).symm) h2)

private lemma blowupProdColoring_fst_ne_of_get_ge {k m t₀ t : ℕ} (ht : t₀ ≤ t)
    (C₀ : TopEdgeLabeling (Fin m) (Fin t₀)) (B : TopEdgeLabeling (Fin k) (Fin 2))
    (c₀ c₁ : Fin t) {u v : Fin k × Fin m} {c : Fin t} (hc : t₀ ≤ c.1)
    (hadj : ((blowupProdColoring ht C₀ B c₀ c₁).labelGraph c).Adj u v) : u.1 ≠ v.1 := by
  obtain ⟨hne, hcol⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp hadj
  intro hfst
  rw [blowupProdColoring_get_same ht C₀ B c₀ c₁ hne hfst] at hcol
  have hv := congrArg Fin.val hcol
  have hlt := (C₀.get u.2 v.2 (fun h2 ↦ hne (Prod.ext hfst h2))).2
  rw [Fin.val_castLE] at hv
  omega

/-- Existence of a critical Gallai `t`-coloring on `zmmwyCap (r(B_n, B_n)) t` vertices
avoiding monochromatic `B_n` (`2 ≤ n ≤ 5`, `2 ≤ t`). -/
theorem exists_critical_gallaiColoring {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    ∀ t : ℕ, 2 ≤ t →
      ∃ C : TopEdgeLabeling (Fin (zmmwyCap (edgeRamseyNumber₂ (bookGraph n) (bookGraph n)) t))
        (Fin t), C.IsGallaiColoring ∧ ∀ c : Fin t, (bookGraph n).Free (C.labelGraph c)
  | 0, ht => absurd ht (by decide)
  | 1, ht => absurd ht (by decide)
  | 2, _ => by
    let R := edgeRamseyNumber₂ (bookGraph n) (bookGraph n)
    have hlt : R - 1 < R := by
      have := four_mul_add_one_le_edgeRamseyNumber₂_bookGraph hn2 hn5; omega
    have hnot : ¬ (⊤ : SimpleGraph (Fin (R - 1))).IsEdgeRamsey₂ (bookGraph n) (bookGraph n) := by
      rw [← edgeRamseyNumber₂_le_iff]; omega
    rw [isEdgeRamsey₂_iff] at hnot
    push Not at hnot
    obtain ⟨C, h0, h1⟩ := hnot
    refine critical_pullback_equiv (finCongr (zmmwyCap_two R)) C
      (TopEdgeLabeling.isGallaiColoring_of_card_le_two (by simp) C) fun c ↦ ?_
    fin_cases c
    · simpa using h0
    · simpa using h1
  | 3, _ => by
    let R := edgeRamseyNumber₂ (bookGraph n) (bookGraph n)
    obtain ⟨C₂, hG₂, hF₂⟩ := exists_critical_gallaiColoring hn2 hn5 2 le_rfl
    let B : TopEdgeLabeling (Fin 2) (Fin 2) := fun _ ↦ 0
    let c₂ : Fin 3 := 2
    let Cprod := blowupProdColoring (k := 2) (m := zmmwyCap R 2) (t₀ := 2) (t := 3)
      (by decide) C₂ B c₂ c₂
    refine critical_pullback_equiv
      ((finCongr (by rw [zmmwyCap_three, zmmwyCap_two] :
        zmmwyCap R 3 = 2 * zmmwyCap R 2)).trans finProdFinEquiv.symm)
      Cprod (isGallaiColoring_blowupProdColoring (by decide) hG₂ B c₂ c₂) fun c ↦ ?_
    by_cases hc : c.1 < 2
    · exact bookFree_blowupProdColoring_lt (by decide) C₂ B c₂ c₂ (by decide) (by decide) hF₂ hc
    · have hc_eq : c = c₂ := Fin.ext (by omega)
      subst hc_eq
      have hfree_top2 : (bookGraph 1).Free (⊤ : SimpleGraph (Fin 2)) := fun ⟨g⟩ ↦ by
        have hcard := Fintype.card_le_of_embedding g.toEmbedding
        simp [Fintype.card_sum] at hcard
      exact bookGraph_free_of_hom hfree_top2 ⟨Prod.fst, fun huv ↦
        blowupProdColoring_fst_ne_of_get_ge (by decide) C₂ B c₂ c₂ (by decide) huv⟩ (by omega)
  | t + 4, _ => by
    let R := edgeRamseyNumber₂ (bookGraph n) (bookGraph n)
    have ht2 : 2 ≤ t + 2 := by omega
    obtain ⟨C₀, hG₀, hF₀⟩ := exists_critical_gallaiColoring hn2 hn5 (t + 2) ht2
    let B : TopEdgeLabeling (Fin 5) (Fin 2) :=
      EdgeLabeling.mk (fun i j _ ↦ if paleyFive.Adj i j then 0 else 1)
        (fun i j _ ↦ by simp only [paleyFive.adj_comm])
    let c₀ : Fin (t + 4) := ⟨t + 2, by omega⟩
    let c₁ : Fin (t + 4) := ⟨t + 3, by omega⟩
    let Cprod := blowupProdColoring (t₀ := t + 2) (t := t + 4) (by omega) C₀ B c₀ c₁
    refine critical_pullback_equiv
      ((finCongr (zmmwyCap_add_two (R := R) ht2)).trans finProdFinEquiv.symm)
      Cprod (isGallaiColoring_blowupProdColoring (by omega) hG₀ B c₀ c₁) fun c ↦ ?_
    by_cases hc : c.1 < t + 2
    · exact bookFree_blowupProdColoring_lt (by omega) C₀ B c₀ c₁
        (by simp [c₀]) (by simp [c₁]) hF₀ hc
    · rcases (by omega : c.1 = t + 2 ∨ c.1 = t + 3) with hct | hct1
      · have hceq : c = c₀ := Fin.ext hct
        subst hceq
        refine bookGraph_free_of_hom bookFree_paleyFive ⟨Prod.fst, fun {u v} huv ↦ ?_⟩ (by omega)
        have hblk := blowupProdColoring_fst_ne_of_get_ge (by omega) C₀ B c₀ c₁ (by simp [c₀]) huv
        obtain ⟨hne, hcol⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
        rw [blowupProdColoring_get_diff (by omega) C₀ B c₀ c₁ hne hblk] at hcol
        by_contra hna
        have hB1 : B.get u.1 v.1 hblk = 1 := by
          simp only [B, EdgeLabeling.get_mk, hna, ↓reduceIte]
        rw [hB1] at hcol
        simp only [one_ne_zero, ↓reduceIte] at hcol
        have hv := congrArg Fin.val hcol; dsimp [c₁, c₀] at hv; omega
      · have hceq : c = c₁ := Fin.ext hct1
        subst hceq
        refine bookGraph_free_of_hom bookFree_compl_paleyFive
          ⟨Prod.fst, fun {u v} huv ↦ ?_⟩ (by omega)
        have hblk := blowupProdColoring_fst_ne_of_get_ge (by omega) C₀ B c₀ c₁ (by simp [c₁]) huv
        obtain ⟨hne, hcol⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
        rw [blowupProdColoring_get_diff (by omega) C₀ B c₀ c₁ hne hblk] at hcol
        refine (compl_adj paleyFive u.1 v.1).mpr ⟨hblk, fun hadj ↦ ?_⟩
        have hB0 : B.get u.1 v.1 hblk = 0 := by
          simp only [B, EdgeLabeling.get_mk, hadj, ↓reduceIte]
        rw [hB0] at hcol
        simp only [↓reduceIte] at hcol
        have hv := congrArg Fin.val hcol; dsimp [c₀, c₁] at hv; omega

end Papers.arxiv_2608_12673
