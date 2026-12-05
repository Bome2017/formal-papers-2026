module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Brignall, Michal Opler, Vincent
   Vatter, "Linear clique-width and modular decomposition", arXiv:2602.22089,
   https://arxiv.org/abs/2602.22089. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.QuasiThreshold
public import Papers.arxiv_2602_22089.SinkLowerBounds

/-!
# Universal Quasi-Threshold Graphs `Q_t` and `\overline{Q}_s`

This module formalizes Section 2 of Robert Brignall, Michal Opler, and
Vincent Vatter, *Linear clique-width and modular decomposition* (`arXiv:2602.22089v1`):

1. **Universal quasi-threshold graphs `Q_t` and their complements `\overline{Q}_s`**
   (`fig:ext1`, Section 2):
   - `univQTVert t` and `univQTG t`: $Q_0 = \emptyset$, $Q_1 = K_1$, and
     $Q_{t+1} = (K_1 \ast Q_t) \uplus Q_t$ for $t \ge 1$.
   - `univCoQTVert s` and `univCoQTG s`: $\overline{Q}_0 = \emptyset$, $\overline{Q}_1 = K_1$, and
     $\overline{Q}_{s+1} = (K_1 \uplus \overline{Q}_s) \ast \overline{Q}_s$ for $s \ge 1$, together
     with the complementation isomorphism `univCoQTG t ≃g (univQTG t)ᶜ`.
   - Membership in `IsQuasiThreshold` / `IsCoQuasiThreshold`, order monotonicity `Q_k ↪g Q_t`, and
     connectivity dichotomies (`Q_t` disconnected and `\overline{Q}_t` connected for $t \ge 2$).
2. **Universality**:
   - `obs_universal_qt`: every finite quasi-threshold graph embeds into `Q_t` for some `t`.
   - `obs_universal_coqt`: every finite co-quasi-threshold graph embeds into `\overline{Q}_s` for
     some `s`.
3. **Unboundedness of linear clique-width (Section 2, paragraph following `obs:universal`)**:
   - Recursive quasi-threshold family `ternaryQT k` (`H_0 = K_2`,
     `H_{k+1} = K_1 ⋆ (H_k ⊕ H_k ⊕ H_k)`) proving `¬ HasSinkLcw (ternaryQT k) (k + 2)` and
     `¬ (ternaryQT k ⊕g ternaryQT k).HasLinearCliqueWidth (k + 2)`, hence unbounded linear
     clique-width across `{Q_t}`, `{\overline{Q}_s}`, quasi-threshold, and co-quasi-threshold
     graphs (`unbounded_lcw_univQT`, `unbounded_lcw_univCoQT`, `unbounded_lcw_quasiThreshold`,
     `unbounded_lcw_coQuasiThreshold`).

## Main declarations

* `Papers.arxiv_2602_22089.univQTVert`, `Papers.arxiv_2602_22089.univQTG`
* `Papers.arxiv_2602_22089.univCoQTVert`, `Papers.arxiv_2602_22089.univCoQTG`
* `Papers.arxiv_2602_22089.univCoQT_iso_compl`
* `Papers.arxiv_2602_22089.univQT_embedding_of_le`,
  `Papers.arxiv_2602_22089.univCoQT_embedding_of_le`
* `Papers.arxiv_2602_22089.isQuasiThreshold_univQT`,
  `Papers.arxiv_2602_22089.isCoQuasiThreshold_univCoQT`
* `Papers.arxiv_2602_22089.not_connected_univQT`, `Papers.arxiv_2602_22089.connected_univCoQT`
* `Papers.arxiv_2602_22089.obs_universal_qt`, `Papers.arxiv_2602_22089.obs_universal_coqt`
* `Papers.arxiv_2602_22089.ternaryQTVert`, `Papers.arxiv_2602_22089.ternaryQT`
* `Papers.arxiv_2602_22089.unbounded_lcw_univQT`,
  `Papers.arxiv_2602_22089.unbounded_lcw_univCoQT`,
  `Papers.arxiv_2602_22089.unbounded_lcw_quasiThreshold`,
  `Papers.arxiv_2602_22089.unbounded_lcw_coQuasiThreshold`

## Source correspondence

* `lcw-mod-decomp.tex` (`arXiv:2602.22089v1`):
  Section 2, Figure 1, display definitions of `Q_t` and
  `\overline{Q}_s`, and unboundedness of `\lcw(Q_t)` and
  `\lcw(\overline{Q}_s)`.

## Formalization Notes

None.
-/

@[expose] public section

open Function SimpleGraph

namespace Papers.arxiv_2602_22089

/-! ### Universal quasi-threshold graphs `Q_t` and complements `\overline{Q}_s` -/

/-- Vertex type for the universal quasi-threshold graph `Q_t` (`t ≥ 1`; `Empty` at `0`). -/
def univQTVert : ℕ → Type
  | 0 => Empty
  | 1 => Unit
  | n + 2 => (Unit ⊕ univQTVert (n + 1)) ⊕ univQTVert (n + 1)

instance instFintypeUnivQTVert : ∀ t : ℕ, Fintype (univQTVert t)
  | 0 => inferInstanceAs (Fintype Empty)
  | 1 => inferInstanceAs (Fintype Unit)
  | n + 2 =>
      let _ := instFintypeUnivQTVert (n + 1)
      inferInstanceAs (Fintype ((Unit ⊕ univQTVert (n + 1)) ⊕ univQTVert (n + 1)))

instance instDecidableEqUnivQTVert : ∀ t : ℕ, DecidableEq (univQTVert t)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | 1 => inferInstanceAs (DecidableEq Unit)
  | n + 2 =>
      let _ := instDecidableEqUnivQTVert (n + 1)
      inferInstanceAs (DecidableEq ((Unit ⊕ univQTVert (n + 1)) ⊕ univQTVert (n + 1)))

/-- Universal quasi-threshold graph `Q_t`: `Q_1 = K_1` and
`Q_t = (K_1 ⋆ Q_{t - 1}) ⊕ Q_{t - 1}` for `t ≥ 2`. -/
def univQTG : (t : ℕ) → SimpleGraph (univQTVert t)
  | 0 => ⊥
  | 1 => ⊤
  | n + 2 => ((⊤ : SimpleGraph Unit).join (univQTG (n + 1))) ⊕g (univQTG (n + 1))

instance instDecidableRelUnivQTGAdj : ∀ t : ℕ, DecidableRel (univQTG t).Adj
  | 0 => inferInstanceAs (DecidableRel (⊥ : SimpleGraph Empty).Adj)
  | 1 => inferInstanceAs (DecidableRel (⊤ : SimpleGraph Unit).Adj)
  | n + 2 => fun x y ↦ match x, y with
      | .inl (.inl u), .inl (.inl v) =>
          inferInstanceAs (Decidable ((⊤ : SimpleGraph Unit).Adj u v))
      | .inl (.inl _), .inl (.inr _) => isTrue trivial
      | .inl (.inr _), .inl (.inl _) => isTrue trivial
      | .inl (.inr u), .inl (.inr v) => instDecidableRelUnivQTGAdj (n + 1) u v
      | .inl _, .inr _ => isFalse (by simp [univQTG])
      | .inr _, .inl _ => isFalse (by simp [univQTG])
      | .inr u, .inr v => instDecidableRelUnivQTGAdj (n + 1) u v

/-- Vertex type for the universal co-quasi-threshold graph `\overline{Q}_s`
(`s ≥ 1`; `Empty` at `0`). -/
def univCoQTVert : ℕ → Type
  | 0 => Empty
  | 1 => Unit
  | n + 2 => (Unit ⊕ univCoQTVert (n + 1)) ⊕ univCoQTVert (n + 1)

instance instFintypeUnivCoQTVert : ∀ s : ℕ, Fintype (univCoQTVert s)
  | 0 => inferInstanceAs (Fintype Empty)
  | 1 => inferInstanceAs (Fintype Unit)
  | n + 2 =>
      let _ := instFintypeUnivCoQTVert (n + 1)
      inferInstanceAs (Fintype ((Unit ⊕ univCoQTVert (n + 1)) ⊕ univCoQTVert (n + 1)))

instance instDecidableEqUnivCoQTVert : ∀ s : ℕ, DecidableEq (univCoQTVert s)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | 1 => inferInstanceAs (DecidableEq Unit)
  | n + 2 =>
      let _ := instDecidableEqUnivCoQTVert (n + 1)
      inferInstanceAs (DecidableEq ((Unit ⊕ univCoQTVert (n + 1)) ⊕ univCoQTVert (n + 1)))

/-- Universal co-quasi-threshold graph `\overline{Q}_s`: `\overline{Q}_1 = K_1` and
`\overline{Q}_s = (K_1 ⊕ \overline{Q}_{s - 1}) ⋆ \overline{Q}_{s - 1}` for `s ≥ 2`. -/
def univCoQTG : (s : ℕ) → SimpleGraph (univCoQTVert s)
  | 0 => ⊥
  | 1 => ⊤
  | n + 2 => ((⊤ : SimpleGraph Unit) ⊕g (univCoQTG (n + 1))).join (univCoQTG (n + 1))

instance instDecidableRelUnivCoQTGAdj : ∀ s : ℕ, DecidableRel (univCoQTG s).Adj
  | 0 => inferInstanceAs (DecidableRel (⊥ : SimpleGraph Empty).Adj)
  | 1 => inferInstanceAs (DecidableRel (⊤ : SimpleGraph Unit).Adj)
  | n + 2 => fun x y ↦ match x, y with
      | .inl (.inl u), .inl (.inl v) =>
          inferInstanceAs (Decidable ((⊤ : SimpleGraph Unit).Adj u v))
      | .inl (.inl _), .inl (.inr _) => isFalse (by simp [univCoQTG])
      | .inl (.inr _), .inl (.inl _) => isFalse (by simp [univCoQTG])
      | .inl (.inr u), .inl (.inr v) => instDecidableRelUnivCoQTGAdj (n + 1) u v
      | .inl _, .inr _ => isTrue trivial
      | .inr _, .inl _ => isTrue trivial
      | .inr u, .inr v => instDecidableRelUnivCoQTGAdj (n + 1) u v

/-- Nonempty witness on `univQTVert t` whenever `1 ≤ t`. -/
theorem nonempty_univQTVert {t : ℕ} (ht : 1 ≤ t) : Nonempty (univQTVert t) := by
  induction t with
  | zero => omega
  | succ m _ =>
      cases m with
      | zero => exact ⟨()⟩
      | succ k => exact ⟨.inl (.inl ())⟩

/-- Canonical isomorphism `\overline{Q}_s ≃g Q_sᶜ`. -/
def univCoQT_iso_compl : (s : ℕ) → univCoQTG s ≃g (univQTG s)ᶜ
  | 0 => { toEquiv := Equiv.refl _, map_rel_iff' := fun {a} ↦ a.elim }
  | 1 =>
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} ↦ by
          change (⊤ : SimpleGraph Unit)ᶜ.Adj a b ↔ (⊤ : SimpleGraph Unit).Adj a b
          cases a; cases b; simp }
  | n + 2 =>
      let recIso := univCoQT_iso_compl (n + 1)
      let e1 : (⊤ : SimpleGraph Unit) ≃g (⊤ : SimpleGraph Unit)ᶜ :=
        { toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} ↦ by cases a; cases b; simp }
      let eLeft : ((⊤ : SimpleGraph Unit) ⊕g univCoQTG (n + 1)) ≃g
          ((⊤ : SimpleGraph Unit).join (univQTG (n + 1)))ᶜ :=
        ⟨(e1.toEquiv.sumCongr recIso.toEquiv), fun {x y} ↦ by
          rcases x with u | x' <;> rcases y with v | y'
          · cases u; cases v; simp
          · simp
          · simp
          · simpa [sum_adj_inr, compl_adj, join_adj_inr] using recIso.map_adj_iff⟩
      let eAll : ((⊤ : SimpleGraph Unit) ⊕g univCoQTG (n + 1)).join (univCoQTG (n + 1)) ≃g
          (((⊤ : SimpleGraph Unit).join (univQTG (n + 1)))ᶜ.join (univQTG (n + 1))ᶜ) :=
        SimpleGraph.Iso.joinCongr eLeft recIso
      eAll.trans ⟨Equiv.refl _, fun {x y} ↦ by
        change (((⊤ : SimpleGraph Unit).join (univQTG (n + 1))) ⊕g (univQTG (n + 1)))ᶜ.Adj x y ↔ _
        rcases x with (⟨⟩ | x₁) | x₂ <;> rcases y with (⟨⟩ | y₁) | y₂ <;>
          simp [compl_adj]⟩

/-- Every `Q_t` is quasi-threshold. -/
theorem isQuasiThreshold_univQT (t : ℕ) : (univQTG t).IsQuasiThreshold := by
  induction t with
  | zero =>
      change (⊥ : SimpleGraph Empty).IsQuasiThreshold
      exact .of_subsingleton _
  | succ m ih =>
      cases m with
      | zero =>
          change (⊤ : SimpleGraph Unit).IsQuasiThreshold
          exact .of_subsingleton _
      | succ k => exact .sum ih.join_unit ih

/-- Every `\overline{Q}_s` is co-quasi-threshold. -/
theorem isCoQuasiThreshold_univCoQT (s : ℕ) : (univCoQTG s).IsCoQuasiThreshold := by
  rw [isCoQuasiThreshold_iff]
  exact ((univCoQT_iso_compl s).compl.isQuasiThreshold_iff).mpr
    (by simpa only [compl_compl] using isQuasiThreshold_univQT s)

/-- Vertex equivalence `univQTVert 2 ≃ Fin 3`. -/
def univQT_two_equiv : univQTVert 2 ≃ Fin 3 where
  toFun
    | .inl (.inl ()) => 0
    | .inl (.inr ()) => 2
    | .inr () => 1
  invFun
    | 0 => .inl (.inl ())
    | 1 => .inr ()
    | 2 => .inl (.inr ())
  left_inv x := by rcases x with (⟨⟩ | ⟨⟩) | ⟨⟩ <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Q_2` is isomorphic to `(pathGraph 3)ᶜ` (`K_1 ⊕ K_2`). -/
def univQT_two_iso : univQTG 2 ≃g (pathGraph 3)ᶜ where
  toEquiv := univQT_two_equiv
  map_rel_iff' {x y} := by
    let x' : (Unit ⊕ Unit) ⊕ Unit := x
    let y' : (Unit ⊕ Unit) ⊕ Unit := y
    change (pathGraph 3)ᶜ.Adj (univQT_two_equiv x') (univQT_two_equiv y') ↔
      (((⊤ : SimpleGraph Unit).join (⊤ : SimpleGraph Unit)) ⊕g (⊤ : SimpleGraph Unit)).Adj x' y'
    rcases x' with (⟨⟩ | ⟨⟩) | ⟨⟩ <;> rcases y' with (⟨⟩ | ⟨⟩) | ⟨⟩
    · simp [univQT_two_equiv]
    · simp [univQT_two_equiv, compl_adj, pathGraph_adj]
    · simp [univQT_two_equiv, compl_adj, pathGraph_adj]
    · simp [univQT_two_equiv, compl_adj, pathGraph_adj]
    · simp [univQT_two_equiv]
    · simp [univQT_two_equiv, compl_adj, pathGraph_adj]
    · simp [univQT_two_equiv, compl_adj, pathGraph_adj]
    · simp [univQT_two_equiv, compl_adj, pathGraph_adj]
    · simp [univQT_two_equiv]

/-- `\overline{Q}_2` is isomorphic to `pathGraph 3` (`P_3`). -/
def univCoQT_two_iso : univCoQTG 2 ≃g pathGraph 3 :=
  (univCoQT_iso_compl 2).trans ((SimpleGraph.Iso.compl univQT_two_iso).trans
    ⟨Equiv.refl _, fun {_ _} ↦ by simp⟩)

/-- Canonical one-step embedding `Q_t ↪g Q_{t + 1}` for `1 ≤ t`. -/
def univQT_embedding_succ {t : ℕ} (ht : 1 ≤ t) : univQTG t ↪g univQTG (t + 1) :=
  match t, ht with
  | n + 1, _ =>
      show univQTG (n + 1) ↪g
          ((⊤ : SimpleGraph Unit).join (univQTG (n + 1))) ⊕g univQTG (n + 1) from
        SimpleGraph.Embedding.sumInr

/-- Monotonicity: for `1 ≤ k ≤ t`, `Q_k` embeds as an induced subgraph into `Q_t`. -/
def univQT_embedding_of_le {k t : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t) : univQTG k ↪g univQTG t :=
  match t with
  | 0 => absurd (le_trans hk hkt) (by decide)
  | m + 1 =>
      if h : k = m + 1 then h ▸ SimpleGraph.Embedding.refl
      else (univQT_embedding_succ (by omega : 1 ≤ m)).comp
        (univQT_embedding_of_le hk (by omega))

/-- Monotonicity: for `1 ≤ k ≤ s`, `\overline{Q}_k` embeds as an induced subgraph into
`\overline{Q}_s`. -/
def univCoQT_embedding_of_le {k s : ℕ} (hk : 1 ≤ k) (hks : k ≤ s) :
    univCoQTG k ↪g univCoQTG s :=
  let e1 : univCoQTG k ≃g (univQTG k)ᶜ := univCoQT_iso_compl k
  let e2 : (univQTG s)ᶜ ≃g univCoQTG s := (univCoQT_iso_compl s).symm
  e2.toEmbedding.comp ((SimpleGraph.Embedding.complEquiv (univQT_embedding_of_le hk hks)).comp
    e1.toEmbedding)

/-- Embedding `K_1 ⋆ Q_t ↪g Q_{t + 1}` for `t ≥ 1`. -/
def join_unit_univQT_embedding {t : ℕ} (ht : 1 ≤ t) :
    ((⊤ : SimpleGraph Unit).join (univQTG t)) ↪g univQTG (t + 1) :=
  match t, ht with
  | _ + 1, _ => SimpleGraph.Embedding.sumInl

/-- Embedding `Q_t ⊕ Q_t ↪g Q_{t + 1}` for `t ≥ 1`. -/
def sum_univQT_embedding {t : ℕ} (ht : 1 ≤ t) :
    (univQTG t ⊕g univQTG t) ↪g univQTG (t + 1) :=
  match t, ht with
  | n + 1, _ =>
      show (univQTG (n + 1) ⊕g univQTG (n + 1)) ↪g
          ((⊤ : SimpleGraph Unit).join (univQTG (n + 1))) ⊕g (univQTG (n + 1)) from
        SimpleGraph.Embedding.sum SimpleGraph.Embedding.joinInr SimpleGraph.Embedding.refl

/-- For every `t ≥ 2`, `Q_t` is disconnected. -/
theorem not_connected_univQT {t : ℕ} (ht : 2 ≤ t) : ¬ (univQTG t).Connected := by
  rcases Nat.exists_eq_add_of_le' ht with ⟨m, rfl⟩
  intro hconn
  obtain ⟨u₀⟩ := nonempty_univQTVert (t := m + 1) (by omega)
  have hnr : ¬ (univQTG (m + 2)).Reachable (.inl (.inl ())) (.inr u₀) := by
    change ¬ (((⊤ : SimpleGraph Unit).join (univQTG (m + 1))) ⊕g (univQTG (m + 1))).Reachable
      (.inl (.inl ())) (.inr u₀)
    exact not_reachable_sum_inl_inr _ _
  exact hnr (hconn.preconnected _ _)

/-- For every `s ≥ 2`, `\overline{Q}_s` is connected. -/
theorem connected_univCoQT {s : ℕ} (hs : 2 ≤ s) : (univCoQTG s).Connected := by
  have hdisc : ¬ (univQTG s).Connected := not_connected_univQT hs
  have : Nonempty (univQTVert s) := nonempty_univQTVert (by omega)
  have hcomp : (univQTG s)ᶜ.Connected := connected_compl_of_not_connected hdisc
  exact (univCoQT_iso_compl s).connected_iff.mpr hcomp

/-! ### Universality (`obs:universal`) -/

private lemma univQT_of_join_subsingleton {V : Type*} [Subsingleton V]
    {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {t : ℕ} (ht : 1 ≤ t)
    (eH : H ↪g univQTG t) : ∃ t' ≥ 1, Nonempty (G.join H ↪g univQTG t') := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    have eV : G ≃g (⊤ : SimpleGraph Unit) :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ v₀
        left_inv := fun v ↦ Subsingleton.elim _ _
        right_inv := fun () ↦ rfl
        map_rel_iff' := fun {a b} ↦ by simp [Subsingleton.elim a b] }
    have eJoin : G.join H ≃g (⊤ : SimpleGraph Unit).join H :=
      SimpleGraph.Iso.joinCongr eV (RelIso.refl H.Adj)
    have f1 : (⊤ : SimpleGraph Unit).join H ↪g (⊤ : SimpleGraph Unit).join (univQTG t) :=
      SimpleGraph.Embedding.join SimpleGraph.Embedding.refl eH
    refine ⟨t + 1, by omega, ⟨(join_unit_univQT_embedding ht).comp
      (f1.comp eJoin.toEmbedding)⟩⟩
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have eJoin : G.join H ≃g H :=
      { toEquiv :=
          { toFun := Sum.elim (fun v ↦ (IsEmpty.false v).elim) id
            invFun := .inr
            left_inv := fun x ↦ by
              rcases x with v | w
              · exact (IsEmpty.false v).elim
              · rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := fun {a b} ↦ by
          rcases a with v | a' <;> rcases b with v' | b'
          · exact (IsEmpty.false v).elim
          · exact (IsEmpty.false v).elim
          · exact (IsEmpty.false v').elim
          · exact Iff.rfl }
    exact ⟨t, ht, ⟨eH.comp eJoin.toEmbedding⟩⟩

universe u

private lemma exists_univQT_embedding_aux :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsQuasiThreshold →
      ∃ t ≥ 1, Nonempty (G ↪g univQTG t) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hcard hG
    classical
    by_cases hsub : Subsingleton V
    · refine ⟨1, le_rfl, ⟨⟨⟨fun _ ↦ (), fun _ _ _ ↦ Subsingleton.elim _ _⟩,
        fun {a b} ↦ ?_⟩⟩⟩
      change (⊤ : SimpleGraph Unit).Adj () () ↔ G.Adj a b
      rw [Subsingleton.elim a b]
      simp
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      rw [isQuasiThreshold_iff_isCograph_and_free_cycleGraph4] at hG
      rcases hG with ⟨hP4, hC4⟩
      by_cases hconn : G.Connected
      · obtain ⟨u, hu⟩ :=
          exists_universal_of_connected_of_isCograph_of_free_cycleGraph4 hconn hP4 hC4
        let U : Set V := {u}ᶜ
        have hlt : Fintype.card U < n := by
          subst hcard
          refine Fintype.card_lt_of_injective_of_notMem (Subtype.val : U → V)
            Subtype.coe_injective (b := u) ?_
          rintro ⟨x, hx⟩; exact x.2 hx
        obtain ⟨t, ht, ⟨eU⟩⟩ := ih _ hlt (G.induce U) rfl
          ((isQuasiThreshold_iff_isCograph_and_free_cycleGraph4.mpr ⟨hP4, hC4⟩).induce U)
        have hall : ∀ ⦃x y : V⦄, x ∈ ({u} : Set V) → y ∉ ({u} : Set V) → G.Adj x y := by
          intro x y hx hy
          rw [Set.mem_singleton_iff] at hx hy
          subst hx; exact hu y hy
        obtain ⟨t', ht', ⟨eJ⟩⟩ := univQT_of_join_subsingleton (G := G.induce {u}) ht eU
        exact ⟨t', ht', ⟨eJ.comp (induceComplJoinIso G {u} hall).symm.toEmbedding⟩⟩
      · obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
        let A : Set V := (G.connectedComponentMk v₀).supp
        have hAne : A.Nonempty := ⟨v₀, rfl⟩
        have hAcne : Aᶜ.Nonempty := by
          by_contra hnot
          have hcov : ∀ x : V, x ∈ A := fun x ↦ by
            by_contra hx; exact hnot ⟨x, hx⟩
          exact hconn ⟨fun x y ↦ ConnectedComponent.exact ((hcov x).trans (hcov y).symm)⟩
        have hno : ∀ ⦃x y : V⦄, x ∈ A → y ∉ A → ¬ G.Adj x y := fun x y hx hy hadj ↦
          hy ((G.connectedComponentMk v₀).mem_supp_of_adj_mem_supp hx hadj)
        obtain ⟨a, ha⟩ := hAne
        obtain ⟨b, hb⟩ := hAcne
        have hltA : Fintype.card A < n := by
          subst hcard
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : A → V)
            Subtype.coe_injective (b := b) fun ⟨x, hx⟩ ↦ hb (hx ▸ x.2)
        have hltAc : Fintype.card ↥Aᶜ < n := by
          subst hcard
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : ↥Aᶜ → V)
            Subtype.coe_injective (b := a) fun ⟨x, hx⟩ ↦ x.2 (hx ▸ ha)
        have hGqt : G.IsQuasiThreshold :=
          isQuasiThreshold_iff_isCograph_and_free_cycleGraph4.mpr ⟨hP4, hC4⟩
        obtain ⟨t₁, ht₁, ⟨e₁⟩⟩ := ih _ hltA (G.induce A) rfl (hGqt.induce A)
        obtain ⟨t₂, ht₂, ⟨e₂⟩⟩ := ih _ hltAc (G.induce Aᶜ) rfl (hGqt.induce Aᶜ)
        let t := max t₁ t₂
        have ht : 1 ≤ t := le_trans ht₁ (le_max_left _ _)
        let f₁ : G.induce A ↪g univQTG t := (univQT_embedding_of_le ht₁ (le_max_left _ _)).comp e₁
        let f₂ : G.induce Aᶜ ↪g univQTG t := (univQT_embedding_of_le ht₂ (le_max_right _ _)).comp e₂
        refine ⟨t + 1, by omega, ⟨((sum_univQT_embedding ht).comp
          (SimpleGraph.Embedding.sum f₁ f₂)).comp
          (induceComplSumIso G A hno).symm.toEmbedding⟩⟩

/-- Universality (`\label{obs:universal}`, first part): for every finite quasi-threshold graph
`G`, there exists `t ≥ 1` such that `G` embeds as an induced subgraph into `Q_t`. -/
theorem obs_universal_qt {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsQuasiThreshold) :
    ∃ t ≥ 1, G ⊴ univQTG t := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨t, ht, ⟨e⟩⟩ := exists_univQT_embedding_aux (Fintype.card V) G rfl hG
  exact ⟨t, ht, e.isIndContained⟩

/-- Universality (`\label{obs:universal}`, second part): for every finite co-quasi-threshold
graph `G`, there exists `s ≥ 1` such that `G` embeds as an induced subgraph into
`\overline{Q}_s`. -/
theorem obs_universal_coqt {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCoQuasiThreshold) : ∃ s ≥ 1, G ⊴ univCoQTG s := by
  rw [isCoQuasiThreshold_iff] at hG
  obtain ⟨s, hs, hle⟩ := obs_universal_qt hG
  have h1 : Gᶜᶜ ⊴ (univQTG s)ᶜ := compl_isIndContained_compl.mpr hle
  rw [compl_compl] at h1
  exact ⟨s, hs, h1.trans (univCoQT_iso_compl s).symm.isIndContained⟩

/-! ### Unboundedness of linear clique-width for quasi-threshold graphs -/

/-- Vertex type for the recursive quasi-threshold family `H_k` (`H_0 = K_2`,
`H_{k+1} = K_1 ⋆ (H_k ⊕ H_k ⊕ H_k)`). -/
def ternaryQTVert : ℕ → Type
  | 0 => Fin 2
  | k + 1 => Unit ⊕ ((ternaryQTVert k ⊕ ternaryQTVert k) ⊕ ternaryQTVert k)

instance instFintypeTernaryQTVert : ∀ k : ℕ, Fintype (ternaryQTVert k)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | k + 1 =>
      let _ := instFintypeTernaryQTVert k
      inferInstanceAs
        (Fintype (Unit ⊕ ((ternaryQTVert k ⊕ ternaryQTVert k) ⊕ ternaryQTVert k)))

/-- Recursive quasi-threshold family `H_k` with `¬ HasSinkLcw H_k (k + 2)`:
`H_0 = K_2` and `H_{k+1} = K_1 ⋆ (H_k ⊕ H_k ⊕ H_k)`. -/
def ternaryQT : (k : ℕ) → SimpleGraph (ternaryQTVert k)
  | 0 => ⊤
  | k + 1 => (⊤ : SimpleGraph Unit).join ((ternaryQT k ⊕g ternaryQT k) ⊕g ternaryQT k)

/-- Every `ternaryQT k` is a quasi-threshold graph. -/
theorem ternaryQT_isQuasiThreshold (k : ℕ) : (ternaryQT k).IsQuasiThreshold := by
  induction k with
  | zero =>
      let eK2 : (⊤ : SimpleGraph (Fin 2)) ≃g
          ((⊤ : SimpleGraph Unit).join (⊤ : SimpleGraph Unit)) :=
        { toEquiv :=
            { toFun := fun i ↦ if i = 0 then .inl () else .inr ()
              invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
              left_inv := fun i ↦ by fin_cases i <;> rfl
              right_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ <;> rfl }
          map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide }
      exact eK2.isQuasiThreshold_iff.mpr (.join_unit (.of_subsingleton _))
  | succ k ih =>
      exact .join_unit ((ih.sum ih).sum ih)

/-- Every `ternaryQT k` is connected. -/
theorem ternaryQT_connected (k : ℕ) : (ternaryQT k).Connected := by
  induction k with
  | zero =>
      change (⊤ : SimpleGraph (Fin 2)).Connected
      exact connected_top
  | succ k _ =>
      have : Nonempty (ternaryQTVert (k + 1)) := ⟨.inl ()⟩
      have hroot : ∀ z : ternaryQTVert (k + 1), (ternaryQT (k + 1)).Reachable (.inl ()) z := by
        rintro (⟨⟩ | z)
        · exact Reachable.refl _
        · exact Adj.reachable (by simp [ternaryQT])
      exact ⟨fun x y ↦ (hroot x).symm.trans (hroot y)⟩

/-- `ternaryQT k` does not admit a sink-augmented linear `(k + 2)`-expression. -/
theorem not_hasSinkLcw_ternaryQT (k : ℕ) : ¬ HasSinkLcw (ternaryQT k) (k + 2) := by
  induction k with
  | zero => exact not_hasSinkLcw_top_fin2
  | succ k ih =>
      exact not_hasSinkLcw_join_triple (ternaryQT_connected k) (by omega) ih

/-- `ternaryQT k ⊕g ternaryQT k` has linear clique-width strictly greater than `k + 2`. -/
theorem not_hasLinearCliqueWidth_ternaryQT (k : ℕ) :
    ¬ (ternaryQT k ⊕g ternaryQT k).HasLinearCliqueWidth (k + 2) :=
  not_hasLinearCliqueWidth_sum_of_not_hasSinkLcw (ternaryQT_connected k) (by omega)
    (not_hasSinkLcw_ternaryQT k)

/-- Linear clique-width is unbounded on the universal quasi-threshold graphs `Q_t`. -/
theorem unbounded_lcw_univQT (c : ℕ) :
    ∃ t ≥ 1, ¬ (univQTG t).HasLinearCliqueWidth c := by
  have hqt : (ternaryQT c ⊕g ternaryQT c).IsQuasiThreshold :=
    (ternaryQT_isQuasiThreshold c).sum (ternaryQT_isQuasiThreshold c)
  obtain ⟨t, ht, hle⟩ := obs_universal_qt hqt
  obtain ⟨s, ⟨iso⟩⟩ := isIndContained_iff_exists_iso_induce.mp hle
  let emb : (ternaryQT c ⊕g ternaryQT c) ↪g univQTG t :=
    (SimpleGraph.Embedding.induce s).comp iso.toEmbedding
  refine ⟨t, ht, fun hlcw ↦ not_hasLinearCliqueWidth_ternaryQT c ?_⟩
  exact (hlcw.of_embedding emb).mono (by omega : c ≤ c + 2)

/-- Linear clique-width is unbounded on the universal co-quasi-threshold graphs
`\overline{Q}_s`. -/
theorem unbounded_lcw_univCoQT (c : ℕ) :
    ∃ s ≥ 1, ¬ (univCoQTG s).HasLinearCliqueWidth c := by
  obtain ⟨s, hs, hnot⟩ := unbounded_lcw_univQT (c + 1)
  refine ⟨s, hs, fun hlcw ↦ hnot ?_⟩
  have hcompl : (univQTG s)ᶜ.HasLinearCliqueWidth c :=
    ((univCoQT_iso_compl s).hasLinearCliqueWidth_iff c).mp hlcw
  rw [← linearCliqueWidth_le_iff] at hcompl ⊢
  exact le_trans (linearCliqueWidth_compl_le (univQTG s)) (Nat.add_le_add_right hcompl 1)

/-- Quasi-threshold graphs do not have bounded linear clique-width. -/
theorem unbounded_lcw_quasiThreshold (c : ℕ) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.IsQuasiThreshold ∧ ¬ G.HasLinearCliqueWidth c := by
  obtain ⟨t, _, hnot⟩ := unbounded_lcw_univQT c
  exact ⟨univQTVert t, inferInstance, univQTG t, isQuasiThreshold_univQT t, hnot⟩

/-- Co-quasi-threshold graphs do not have bounded linear clique-width. -/
theorem unbounded_lcw_coQuasiThreshold (c : ℕ) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.IsCoQuasiThreshold ∧ ¬ G.HasLinearCliqueWidth c := by
  obtain ⟨s, _, hnot⟩ := unbounded_lcw_univCoQT c
  exact ⟨univCoQTVert s, inferInstance, univCoQTG s, isCoQuasiThreshold_univCoQT s, hnot⟩

end Papers.arxiv_2602_22089
