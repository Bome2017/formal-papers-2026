module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Aoshima, Takashi Horiyama, Atsuki
   Nagao, Fumiya Sakamoto, Hibiki Sato, Kazuhisa Seto, Karin Umebayashi, "Hardness of Forcing
   Unique Perfect Matchings in Bipartite Graphs of Maximum Degree 3", arXiv:2608.18617,
   https://arxiv.org/abs/2608.18617. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18617.AdamsPillar
public import Papers.arxiv_2608_18617.AfshaniPillar
public import Papers.arxiv_2608_18617.DegreeGadget
public import Papers.arxiv_2608_18617.NPMembership
public import Papers.arxiv_2608_18617.Subdivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Set.Card

/-!
# Section 3.2 Theorem 3, Section 4 Degree Reduction ($5 \to 3$), and Main `NP`-Completeness Theorems

Formalizes the remaining compiled results of `arXiv:2608.18617` (`arXiv.tex:364-374, 421-552`)
together with unconditional non-degenerate joint-hypothesis witnesses:

* `Papers.arxiv_2608_18617.thm_AFGPM_NPc` (`\label{AFGPM_NPc}`, `arXiv.tex:364-366`):
  **Theorem 3** — `Anti-ForcingGPM` on bipartite graphs of maximum degree `3` is `NP`-complete.
* `Papers.arxiv_2608_18617.lem_prop_M_2` (`\label{lem:prop_M_2}`, `arXiv.tex:423-427`):
  **Lemma 8** — every perfect matching $M'$ of $G'$ contains a unique external port edge
  $\{v_{i, s}, v_{j_s}\}$ in $G'_{v_i}$, uniquely determining $M'$ within $G'_{v_i}$.
* `Papers.arxiv_2608_18617.lem_one_to_one_ch4` (`\label{lem:one_to_one_ch4}`,
  `arXiv.tex:453-455`): **Lemma 9** — bijection between perfect matchings of $G$ and $G'$.
* `Papers.arxiv_2608_18617.cor_forcingset` (`\label{cor:forcingset}`, `arXiv.tex:485-489`):
  **Corollary 1** — replacing nonempty $F_{M'} \cap E(G'_{v_i})$ by a singleton external port edge
  preserves the forcing property.
* `Papers.arxiv_2608_18617.lem_FPM53_reduction` (`\label{FPM53_reduction}`,
  `arXiv.tex:496-498`): **Lemma 10** — polynomial-time reduction from `ForcingPM` on bipartite
  graphs of maximum degree `5` to `ForcingPM` on bipartite graphs of maximum degree `3`.
* `Papers.arxiv_2608_18617.thm_FPM_NPc` (`\label{FPM_NPc}`, `arXiv.tex:530-532`):
  **Theorem 4** — `ForcingPM` on bipartite graphs of maximum degree `3` is `NP`-complete.
* `Papers.arxiv_2608_18617.thm_AFPM_NPc` (`\label{AFPM_NPc}`, `arXiv.tex:542-544`):
  **Theorem 5** — `Anti-ForcingPM` on bipartite graphs of maximum degree `3` is `NP`-complete.
-/

public section

namespace Papers.arxiv_2608_18617

open _root_.SimpleGraph PaperLib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Deg5To3

/-! ### Theorem 3: `NP`-completeness of `Anti-ForcingGPM` on bipartite max-degree-3 graphs -/

/-- **Theorem 3** (`\label{AFGPM_NPc}`, `arXiv.tex:364-366`): `Anti-ForcingGPM` on bipartite graphs
of maximum degree at most `3` is `NP`-complete. -/
theorem thm_AFGPM_NPc :
    NPComplete encForcingGPMInstance (AntiForcingGPMBipartiteMaxDeg 3) :=
  ⟨AntiForcingGPMBipartiteMaxDeg_mem_NP 3,
    ForcingGPMBipartiteMaxDeg_three_npHard.trans
      (polyTimeReducible_FGPM_AFGPM_bipartiteMaxDeg (by decide : 2 ≤ 3))⟩

/-! ### Typed gadget vertices in `deg5To3Graph G` -/

/-- Unsplit vertex $v$ (`isSplitVert G v = false`) in `(deg5To3Graph G).vertices`. -/
def unsplitVert {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) (hs : isSplitVert G v = false) :
    { z // z ∈ (deg5To3Graph G).vertices } :=
  ⟨unsplitV v, mem_deg5To3Graph_vertices.mpr (Or.inl ⟨v, hv, hs, rfl⟩)⟩

/-- Copy vertex $v_{i, s+1}$ (`0 ≤ s < d`) of a split vertex `v` in `(deg5To3Graph G).vertices`. -/
def copyVert {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) (hs : isSplitVert G v = true)
    (s : ℕ) (hlt : s < (nbrs G v).length) : { z // z ∈ (deg5To3Graph G).vertices } :=
  ⟨copyV v s, mem_deg5To3Graph_vertices.mpr (Or.inr ⟨v, hv, hs, Or.inl ⟨s, hlt, rfl⟩⟩)⟩

/-- Connector vertex $v_{i, (t+1, t+2)}$ (`0 ≤ t < d - 1`) of a split vertex `v` in
`(deg5To3Graph G).vertices`. -/
def connVert {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) (hs : isSplitVert G v = true)
    (t : ℕ) (hlt : t < (nbrs G v).length - 1) : { z // z ∈ (deg5To3Graph G).vertices } :=
  ⟨connV v t, mem_deg5To3Graph_vertices.mpr (Or.inr ⟨v, hv, hs, Or.inr ⟨t, hlt, rfl⟩⟩)⟩

/-- Port vertex in `(deg5To3Graph G).vertices` corresponding to endpoint `u` of edge `{u, w}`. -/
def portVert {G : Graph} {u w : ℕ} (hu : u ∈ G.vertices) (huw : w ∈ nbrs G u) :
    { z // z ∈ (deg5To3Graph G).vertices } :=
  ⟨portV G u w, portV_mem_vertices hu huw⟩

/-- External neighbor $v_{j_{s+1}}$ in `(deg5To3Graph G).vertices` attached to
`copyVert hv hs s hlt`. -/
def extPortVert {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) (s : ℕ) (hlt : s < (nbrs G v).length) :
    { z // z ∈ (deg5To3Graph G).vertices } :=
  portVert ((mem_nbrs.mp (list_getD_mem hlt 0)).1) (mem_nbrs_symm hv (list_getD_mem hlt 0))

@[simp]
private theorem unsplitVert_val {G : Graph} {v : ℕ} (hv : v ∈ G.vertices)
    (hs : isSplitVert G v = false) :
    (unsplitVert hv hs).val = unsplitV v := rfl

@[simp]
theorem copyVert_val {G : Graph} {v : ℕ} (hv : v ∈ G.vertices)
    (hs : isSplitVert G v = true) (s : ℕ) (hlt : s < (nbrs G v).length) :
    (copyVert hv hs s hlt).val = copyV v s := by
  rfl

@[simp]
private theorem connVert_val {G : Graph} {v : ℕ} (hv : v ∈ G.vertices)
    (hs : isSplitVert G v = true) (t : ℕ) (hlt : t < (nbrs G v).length - 1) :
    (connVert hv hs t hlt).val = connV v t := rfl

@[simp]
private theorem portVert_val {G : Graph} {u w : ℕ} (hu : u ∈ G.vertices) (huw : w ∈ nbrs G u) :
    (portVert hu huw).val = portV G u w := rfl

@[simp]
private theorem extPortVert_val {G : Graph} {v : ℕ} (hv : v ∈ G.vertices)
    (s : ℕ) (hlt : s < (nbrs G v).length) :
    (extPortVert hv s hlt).val = portV G ((nbrs G v).getD s 0) v := rfl

private theorem copyVert_eq {G : Graph} {v : ℕ} (hv : v ∈ G.vertices)
    (hs : isSplitVert G v = true) {s₁ s₂ : ℕ} (h₁ : s₁ < (nbrs G v).length)
    (h₂ : s₂ < (nbrs G v).length) (heq : s₁ = s₂) :
    copyVert hv hs s₁ h₁ = copyVert hv hs s₂ h₂ :=
  Subtype.ext (by simp [heq])

private theorem connVert_eq {G : Graph} {v : ℕ} (hv : v ∈ G.vertices)
    (hs : isSplitVert G v = true) {t₁ t₂ : ℕ} (h₁ : t₁ < (nbrs G v).length - 1)
    (h₂ : t₂ < (nbrs G v).length - 1) (heq : t₁ = t₂) :
    connVert hv hs t₁ h₁ = connVert hv hs t₂ h₂ :=
  Subtype.ext (by simp [heq])

private theorem extPortVert_eq {G : Graph} {v : ℕ} (hv : v ∈ G.vertices)
    {s₁ s₂ : ℕ} (h₁ : s₁ < (nbrs G v).length) (h₂ : s₂ < (nbrs G v).length) (heq : s₁ = s₂) :
    extPortVert hv s₁ h₁ = extPortVert hv s₂ h₂ :=
  Subtype.ext (by simp [heq])

private theorem portVert_eq_unsplitVert {G : Graph} {v w : ℕ} (hv : v ∈ G.vertices)
    (hs : isSplitVert G v = false) (hvw : w ∈ nbrs G v) :
    portVert hv hvw = unsplitVert hv hs :=
  Subtype.ext (by rw [portVert_val, unsplitVert_val]; dsimp [portV]; rw [hs]; simp)

private theorem portVert_eq_copyVert {G : Graph} {v w : ℕ} (hv : v ∈ G.vertices)
    (hs : isSplitVert G v = true) (hvw : w ∈ nbrs G v) {s : ℕ} (hs_lt : s < (nbrs G v).length)
    (hidx : (nbrs G v).idxOf w = s) :
    portVert hv hvw = copyVert hv hs s hs_lt :=
  Subtype.ext (by rw [portVert_val, copyVert_val]; dsimp [portV]; rw [hs]; simp only [↓reduceIte,
    hidx])

/-! ### Lemma 8: Unique active external port edge and local determination (`arXiv.tex:423-451`) -/

private theorem extPortVert_ne_connVert {G : Graph} {v s t : ℕ} (hv : v ∈ G.vertices)
    (hs : isSplitVert G v = true) (hlt : s < (nbrs G v).length)
    (ht : t < (nbrs G v).length - 1) :
    extPortVert hv s hlt ≠ connVert hv hs t ht := by
  intro heq
  have hv_eq := congrArg Subtype.val heq
  rw [extPortVert_val, connVert_val] at hv_eq
  have hm := portV_mod_ten_le_five (mem_nbrs_symm hv (list_getD_mem hlt 0))
  have hd := (isSplitVert_eq_true_iff.mp hs).2
  rw [hv_eq] at hm
  dsimp [connV] at hm
  omega

private theorem split_right_forced {G : Graph} {M' : (deg5To3Graph G).induced.Subgraph}
    (hM' : M'.IsPerfectMatching) {v s : ℕ} (hv : v ∈ G.vertices) (hs : isSplitVert G v = true)
    (hs_lt : s < (nbrs G v).length)
    (hext : M'.Adj (copyVert hv hs s hs_lt) (extPortVert hv s hs_lt)) :
    ∀ k : ℕ, ∀ hk : s + k < (nbrs G v).length - 1,
      ¬ M'.Adj (copyVert hv hs (s + k) (by omega)) (connVert hv hs (s + k) hk) ∧
      M'.Adj (connVert hv hs (s + k) hk) (copyVert hv hs (s + k + 1) (by omega)) ∧
      ¬ M'.Adj (copyVert hv hs (s + k + 1) (by omega)) (extPortVert hv (s + k + 1) (by omega)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hn_left : ¬ M'.Adj (copyVert hv hs (s + 0) (by omega)) (connVert hv hs (s + 0) hk) := by
      intro hadj
      rw [copyVert_eq hv hs (by omega) hs_lt (Nat.add_zero s)] at hadj
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM' (copyVert hv hs s hs_lt)
      exact extPortVert_ne_connVert hv hs hs_lt hk
        ((huniq _ hext).trans (huniq _ hadj).symm)
    have h_right : M'.Adj (connVert hv hs (s + 0) hk)
        (copyVert hv hs (s + 0 + 1) (by omega)) := by
      obtain ⟨y, hy, -⟩ := Subgraph.isPerfectMatching_iff.mp hM' (connVert hv hs (s + 0) hk)
      rcases (deg5To3Graph_adj_connV hv hs hk).mp (M'.adj_sub hy) with hy1 | hy2
      · exfalso
        have hy_eq : y = copyVert hv hs (s + 0) (by omega) := Subtype.ext hy1
        rw [hy_eq] at hy
        exact hn_left (M'.adj_symm hy)
      · have hy_eq : y = copyVert hv hs (s + 0 + 1) (by omega) := Subtype.ext hy2
        rwa [hy_eq] at hy
    have hn_ext : ¬ M'.Adj (copyVert hv hs (s + 0 + 1) (by omega))
        (extPortVert hv (s + 0 + 1) (by omega)) := by
      intro hext1
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM'
        (copyVert hv hs (s + 0 + 1) (by omega))
      exact extPortVert_ne_connVert hv hs (by omega) hk
        ((huniq _ hext1).trans (huniq _ (M'.adj_symm h_right)).symm)
    exact ⟨hn_left, h_right, hn_ext⟩
  | succ k ih =>
    intro hk
    have hk_prev : s + k < (nbrs G v).length - 1 := by omega
    obtain ⟨_, h_prev_right, _⟩ := ih hk_prev
    have hn_left : ¬ M'.Adj (copyVert hv hs (s + (k + 1)) (by omega))
        (connVert hv hs (s + (k + 1)) hk) := by
      intro hadj
      have hprev' : M'.Adj (copyVert hv hs (s + (k + 1)) (by omega))
          (connVert hv hs (s + k) hk_prev) := by
        rw [copyVert_eq hv hs (by omega) (by omega) (by omega : s + (k + 1) = s + k + 1)]
        exact M'.adj_symm h_prev_right
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM'
        (copyVert hv hs (s + (k + 1)) (by omega))
      have heq := congrArg Subtype.val ((huniq _ hadj).trans (huniq _ hprev').symm)
      rw [connVert_val, connVert_val] at heq
      dsimp [connV] at heq
      omega
    have h_right : M'.Adj (connVert hv hs (s + (k + 1)) hk)
        (copyVert hv hs (s + (k + 1) + 1) (by omega)) := by
      obtain ⟨y, hy, -⟩ := Subgraph.isPerfectMatching_iff.mp hM' (connVert hv hs (s + (k + 1)) hk)
      rcases (deg5To3Graph_adj_connV hv hs hk).mp (M'.adj_sub hy) with hy1 | hy2
      · exfalso
        have hy_eq : y = copyVert hv hs (s + (k + 1)) (by omega) := Subtype.ext hy1
        rw [hy_eq] at hy
        exact hn_left (M'.adj_symm hy)
      · have hy_eq : y = copyVert hv hs (s + (k + 1) + 1) (by omega) := Subtype.ext hy2
        rwa [hy_eq] at hy
    have hn_ext : ¬ M'.Adj (copyVert hv hs (s + (k + 1) + 1) (by omega))
        (extPortVert hv (s + (k + 1) + 1) (by omega)) := by
      intro hext1
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM'
        (copyVert hv hs (s + (k + 1) + 1) (by omega))
      exact extPortVert_ne_connVert hv hs (by omega) hk
        ((huniq _ hext1).trans (huniq _ (M'.adj_symm h_right)).symm)
    exact ⟨hn_left, h_right, hn_ext⟩

private theorem split_left_forced {G : Graph} {M' : (deg5To3Graph G).induced.Subgraph}
    (hM' : M'.IsPerfectMatching) {v s : ℕ} (hv : v ∈ G.vertices) (hs : isSplitVert G v = true)
    (hs_lt : s < (nbrs G v).length)
    (hext : M'.Adj (copyVert hv hs s hs_lt) (extPortVert hv s hs_lt)) :
    ∀ k : ℕ, ∀ hk : k < s,
      M'.Adj (copyVert hv hs (s - 1 - k) (by omega)) (connVert hv hs (s - 1 - k) (by omega)) ∧
      ¬ M'.Adj (connVert hv hs (s - 1 - k) (by omega))
        (copyVert hv hs (s - 1 - k + 1) (by omega)) ∧
      ¬ M'.Adj (copyVert hv hs (s - 1 - k) (by omega))
        (extPortVert hv (s - 1 - k) (by omega)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hn_right : ¬ M'.Adj (connVert hv hs (s - 1 - 0) (by omega))
        (copyVert hv hs (s - 1 - 0 + 1) (by omega)) := by
      intro hadj
      rw [copyVert_eq hv hs (by omega) hs_lt (by omega : s - 1 - 0 + 1 = s)] at hadj
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM' (copyVert hv hs s hs_lt)
      exact extPortVert_ne_connVert hv hs hs_lt (by omega)
        ((huniq _ hext).trans (huniq _ (M'.adj_symm hadj)).symm)
    have h_left : M'.Adj (copyVert hv hs (s - 1 - 0) (by omega))
        (connVert hv hs (s - 1 - 0) (by omega)) := by
      obtain ⟨y, hy, -⟩ := Subgraph.isPerfectMatching_iff.mp hM'
        (connVert hv hs (s - 1 - 0) (by omega))
      rcases (deg5To3Graph_adj_connV hv hs (by omega)).mp (M'.adj_sub hy) with hy1 | hy2
      · have hy_eq : y = copyVert hv hs (s - 1 - 0) (by omega) := Subtype.ext hy1
        rw [hy_eq] at hy
        exact M'.adj_symm hy
      · exfalso
        have hy_eq : y = copyVert hv hs (s - 1 - 0 + 1) (by omega) := Subtype.ext hy2
        rw [hy_eq] at hy
        exact hn_right hy
    have hn_ext : ¬ M'.Adj (copyVert hv hs (s - 1 - 0) (by omega))
        (extPortVert hv (s - 1 - 0) (by omega)) := by
      intro hext1
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM'
        (copyVert hv hs (s - 1 - 0) (by omega))
      exact extPortVert_ne_connVert hv hs (by omega) (by omega)
        ((huniq _ hext1).trans (huniq _ h_left).symm)
    exact ⟨h_left, hn_right, hn_ext⟩
  | succ k ih =>
    intro hk
    obtain ⟨h_prev_left, _, _⟩ := ih (by omega : k < s)
    have hn_right : ¬ M'.Adj (connVert hv hs (s - 1 - (k + 1)) (by omega))
        (copyVert hv hs (s - 1 - (k + 1) + 1) (by omega)) := by
      intro hadj
      have hprev' : M'.Adj (copyVert hv hs (s - 1 - (k + 1) + 1) (by omega))
          (connVert hv hs (s - 1 - k) (by omega)) := by
        rw [copyVert_eq hv hs (by omega) (by omega) (by omega : s - 1 - (k + 1) + 1 = s - 1 - k)]
        exact h_prev_left
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM'
        (copyVert hv hs (s - 1 - (k + 1) + 1) (by omega))
      have heq := congrArg Subtype.val ((huniq _ (M'.adj_symm hadj)).trans (huniq _ hprev').symm)
      rw [connVert_val, connVert_val] at heq
      dsimp [connV] at heq
      omega
    have h_left : M'.Adj (copyVert hv hs (s - 1 - (k + 1)) (by omega))
        (connVert hv hs (s - 1 - (k + 1)) (by omega)) := by
      obtain ⟨y, hy, -⟩ := Subgraph.isPerfectMatching_iff.mp hM'
        (connVert hv hs (s - 1 - (k + 1)) (by omega))
      rcases (deg5To3Graph_adj_connV hv hs (by omega)).mp (M'.adj_sub hy) with hy1 | hy2
      · have hy_eq : y = copyVert hv hs (s - 1 - (k + 1)) (by omega) := Subtype.ext hy1
        rw [hy_eq] at hy
        exact M'.adj_symm hy
      · exfalso
        have hy_eq : y = copyVert hv hs (s - 1 - (k + 1) + 1) (by omega) := Subtype.ext hy2
        rw [hy_eq] at hy
        exact hn_right hy
    have hn_ext : ¬ M'.Adj (copyVert hv hs (s - 1 - (k + 1)) (by omega))
        (extPortVert hv (s - 1 - (k + 1)) (by omega)) := by
      intro hext1
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM'
        (copyVert hv hs (s - 1 - (k + 1)) (by omega))
      exact extPortVert_ne_connVert hv hs (by omega) (by omega)
        ((huniq _ hext1).trans (huniq _ h_left).symm)
    exact ⟨h_left, hn_right, hn_ext⟩

/-- Local determination part of **Lemma 8** (`arXiv.tex:426, 439-450`): once a perfect matching
`M'` of `deg5To3Graph G` contains the external port edge `{v_{i, s+1}, v_{j_{s+1}}}`, all other
external port edges of `v` are excluded from `M'` and every internal path edge of `v` is uniquely
determined. -/
theorem split_gadget_determined_of_ext {G : Graph} {M' : (deg5To3Graph G).induced.Subgraph}
    (hM' : M'.IsPerfectMatching) {v s : ℕ} (hv : v ∈ G.vertices) (hs : isSplitVert G v = true)
    (hs_lt : s < (nbrs G v).length)
    (hext : M'.Adj (copyVert hv hs s hs_lt) (extPortVert hv s hs_lt)) :
    (∀ (s' : ℕ) (hs' : s' < (nbrs G v).length), s' ≠ s →
      ¬ M'.Adj (copyVert hv hs s' hs') (extPortVert hv s' hs')) ∧
    (∀ (t : ℕ) (ht : t < (nbrs G v).length - 1),
      (M'.Adj (copyVert hv hs t (by omega)) (connVert hv hs t ht) ↔ t < s) ∧
      (M'.Adj (connVert hv hs t ht) (copyVert hv hs (t + 1) (by omega)) ↔ s ≤ t)) := by
  constructor
  · intro s' hs' hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hk : s - 1 - s' < s := by omega
      have hn := (split_left_forced hM' hv hs hs_lt hext (s - 1 - s') hk).2.2
      rw [copyVert_eq hv hs (by omega) hs' (by omega),
        extPortVert_eq hv (by omega) hs' (by omega)] at hn
      exact hn
    · have hk : s + (s' - 1 - s) < (nbrs G v).length - 1 := by omega
      have hn := (split_right_forced hM' hv hs hs_lt hext (s' - 1 - s) hk).2.2
      rw [copyVert_eq hv hs (by omega) hs' (by omega),
        extPortVert_eq hv (by omega) hs' (by omega)] at hn
      exact hn
  · intro t ht
    rcases lt_or_ge t s with hlt | hge
    · have hk : s - 1 - t < s := by omega
      obtain ⟨hL, hnR, _⟩ := split_left_forced hM' hv hs hs_lt hext (s - 1 - t) hk
      rw [copyVert_eq hv hs (by omega) (by omega) (by omega : s - 1 - (s - 1 - t) = t),
        connVert_eq hv hs (by omega) ht (by omega : s - 1 - (s - 1 - t) = t)] at hL
      rw [connVert_eq hv hs (by omega) ht (by omega : s - 1 - (s - 1 - t) = t),
        copyVert_eq hv hs (by omega) (by omega) (by omega : s - 1 - (s - 1 - t) + 1 = t + 1)] at hnR
      exact ⟨iff_of_true hL hlt, iff_of_false hnR (by omega)⟩
    · have hk : s + (t - s) < (nbrs G v).length - 1 := by omega
      obtain ⟨hnL, hR, _⟩ := split_right_forced hM' hv hs hs_lt hext (t - s) hk
      rw [copyVert_eq hv hs (by omega) (by omega) (by omega : s + (t - s) = t),
        connVert_eq hv hs hk ht (by omega : s + (t - s) = t)] at hnL
      rw [connVert_eq hv hs hk ht (by omega : s + (t - s) = t),
        copyVert_eq hv hs (by omega) (by omega) (by omega : s + (t - s) + 1 = t + 1)] at hR
      exact ⟨iff_of_false hnL (by omega), iff_of_true hR hge⟩

private theorem exists_active_split_port {G : Graph} {M' : (deg5To3Graph G).induced.Subgraph}
    (hM' : M'.IsPerfectMatching) {v : ℕ} (hv : v ∈ G.vertices) (hs : isSplitVert G v = true) :
    ∃ (s : ℕ) (hs_lt : s < (nbrs G v).length),
      M'.Adj (copyVert hv hs s hs_lt) (extPortVert hv s hs_lt) := by
  by_contra hnone
  push Not at hnone
  have hd4 := (isSplitVert_eq_true_iff.mp hs).1
  have hchain : ∀ (s : ℕ) (hs_lt : s < (nbrs G v).length - 1),
      M'.Adj (copyVert hv hs s (by omega)) (connVert hv hs s hs_lt) := by
    intro s
    induction s with
    | zero =>
      intro hs0
      obtain ⟨y, hy, -⟩ := Subgraph.isPerfectMatching_iff.mp hM'
        (copyVert hv hs 0 (by omega))
      rcases (deg5To3Graph_adj_copyV hv hs (by omega : 0 < (nbrs G v).length)).mp (M'.adj_sub hy)
          with hy_ext | ⟨hpos, _⟩ | ⟨_, hy_conn⟩
      · exfalso
        have hy_eq : y = extPortVert hv 0 (by omega) := Subtype.ext hy_ext
        rw [hy_eq] at hy
        exact hnone 0 (by omega) hy
      · omega
      · have hy_eq : y = connVert hv hs 0 hs0 := Subtype.ext hy_conn
        rwa [hy_eq] at hy
    | succ t ih =>
      intro hst
      have ht_prev : t < (nbrs G v).length - 1 := by omega
      have hprev := ih ht_prev
      obtain ⟨y, hy, -⟩ := Subgraph.isPerfectMatching_iff.mp hM'
        (copyVert hv hs (t + 1) (by omega))
      rcases (deg5To3Graph_adj_copyV hv hs (by omega : t + 1 < (nbrs G v).length)).mp
          (M'.adj_sub hy) with hy_ext | ⟨_, hy_prev⟩ | ⟨_, hy_next⟩
      · exfalso
        have hy_eq : y = extPortVert hv (t + 1) (by omega) := Subtype.ext hy_ext
        rw [hy_eq] at hy
        exact hnone (t + 1) (by omega) hy
      · exfalso
        have hy_eq : y = connVert hv hs t ht_prev := Subtype.ext (by rw [hy_prev]; simp)
        rw [hy_eq] at hy
        obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM' (connVert hv hs t ht_prev)
        have heq := congrArg Subtype.val
          ((huniq _ (M'.adj_symm hprev)).trans (huniq _ (M'.adj_symm hy)).symm)
        rw [copyVert_val, copyVert_val] at heq
        dsimp [copyV] at heq
        omega
      · have hy_eq : y = connVert hv hs (t + 1) hst := Subtype.ext hy_next
        rwa [hy_eq] at hy
  let last := (nbrs G v).length - 1
  have hlast_lt : last < (nbrs G v).length := by omega
  have hprev_lt : last - 1 < (nbrs G v).length - 1 := by omega
  have hprev_match := hchain (last - 1) hprev_lt
  obtain ⟨y, hy, -⟩ := Subgraph.isPerfectMatching_iff.mp hM' (copyVert hv hs last hlast_lt)
  rcases (deg5To3Graph_adj_copyV hv hs hlast_lt).mp (M'.adj_sub hy) with
      hy_ext | ⟨_, hy_prev⟩ | ⟨hlt_bad, _⟩
  · have hy_eq : y = extPortVert hv last hlast_lt := Subtype.ext hy_ext
    rw [hy_eq] at hy
    exact hnone last hlast_lt hy
  · have hy_eq : y = connVert hv hs (last - 1) hprev_lt := Subtype.ext hy_prev
    rw [hy_eq] at hy
    obtain ⟨_, -, huniq⟩ :=
      Subgraph.isPerfectMatching_iff.mp hM' (connVert hv hs (last - 1) hprev_lt)
    have heq := congrArg Subtype.val
      ((huniq _ (M'.adj_symm hprev_match)).trans (huniq _ (M'.adj_symm hy)).symm)
    rw [copyVert_val, copyVert_val] at heq
    dsimp [copyV] at heq
    omega
  · omega

/-- **Lemma 8** (`\label{lem:prop_M_2}`, `arXiv.tex:423-427`): for any perfect matching `M'` of
`G' = deg5To3Graph G` and any split vertex `v` (`isSplitVert G v = true`), `M'` contains a unique
external port edge `{v_{i, s+1}, v_{j_{s+1}}}` in $G'_{v_i}$, and that index `s` uniquely
determines all internal edges of `M'` within $G'_{v_i}$. -/
theorem lem_prop_M_2 {G : Graph} {M' : (deg5To3Graph G).induced.Subgraph}
    (hM' : M'.IsPerfectMatching) {v : ℕ} (hv : v ∈ G.vertices) (hs : isSplitVert G v = true) :
    ∃! s : Fin (nbrs G v).length,
      M'.Adj (copyVert hv hs s.val s.2) (extPortVert hv s.val s.2) ∧
      (∀ (t : ℕ) (ht : t < (nbrs G v).length - 1),
        (M'.Adj (copyVert hv hs t (by omega)) (connVert hv hs t ht) ↔ t < s.val) ∧
        (M'.Adj (connVert hv hs t ht) (copyVert hv hs (t + 1) (by omega)) ↔ s.val ≤ t)) := by
  obtain ⟨s, hs_lt, hext⟩ := exists_active_split_port hM' hv hs
  obtain ⟨huniq_ext, hint⟩ := split_gadget_determined_of_ext hM' hv hs hs_lt hext
  refine ⟨⟨s, hs_lt⟩, ⟨hext, hint⟩, ?_⟩
  rintro ⟨s', hs'_lt⟩ ⟨hext', _⟩
  apply Fin.ext
  by_contra hne
  exact huniq_ext s' hs'_lt hne hext'

/-! ### Lemma 9: One-to-one correspondence between perfect matchings (`arXiv.tex:453-481`) -/

/-- Projection of a subgraph `M'` of `(deg5To3Graph G).induced` onto `G.induced`. -/
def projDegPM (G : Graph) (M' : (deg5To3Graph G).induced.Subgraph) : G.induced.Subgraph where
  verts := Set.univ
  Adj u w := ∃ huw : w.val ∈ nbrs G u.val,
    M'.Adj (portVert u.2 huw) (portVert w.2 (mem_nbrs_symm u.2 huw))
  adj_sub := by
    intro u w ⟨huw, _⟩
    exact ((mem_nbrs_iff_adj u.2).mp huw).2
  edge_vert := fun _ ↦ Set.mem_univ _
  symm := ⟨fun u w ⟨huw, hadj⟩ ↦ ⟨mem_nbrs_symm u.2 huw, M'.adj_symm hadj⟩⟩

theorem projDegPM_adj {G : Graph} {M' : (deg5To3Graph G).induced.Subgraph}
    {u w : { v // v ∈ G.vertices }} :
    (projDegPM G M').Adj u w ↔
      ∃ huw : w.val ∈ nbrs G u.val,
        M'.Adj (portVert u.2 huw) (portVert w.2 (mem_nbrs_symm u.2 huw)) := by
  rfl

theorem isPerfectMatching_projDegPM {G : Graph} {M' : (deg5To3Graph G).induced.Subgraph}
    (hM' : M'.IsPerfectMatching) :
    (projDegPM G M').IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro u
  cases hs : isSplitVert G u.val
  · obtain ⟨y, hy, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM' (unsplitVert u.2 hs)
    obtain ⟨w, huw, hy_eq⟩ := (deg5To3Graph_adj_unsplitV u.2 hs).mp (M'.adj_sub hy)
    have hw : w ∈ G.vertices := (mem_nbrs.mp huw).1
    refine ⟨⟨w, hw⟩, ⟨huw, ?_⟩, ?_⟩
    · rw [portVert_eq_unsplitVert u.2 hs huw]
      have hy_port : portVert hw (mem_nbrs_symm u.2 huw) = y := Subtype.ext hy_eq.symm
      rwa [hy_port]
    · rintro w' ⟨huw', hadj'⟩
      apply Subtype.ext
      rw [portVert_eq_unsplitVert u.2 hs huw'] at hadj'
      have heq_y := congrArg Subtype.val ((huniq _ hadj').trans (huniq _ hy).symm)
      rw [portVert_val, hy_eq] at heq_y
      have hd := congrArg (· / 10) heq_y
      rw [portV_div_ten (mem_nbrs_symm u.2 huw'), portV_div_ten (mem_nbrs_symm u.2 huw)] at hd
      exact hd
  · obtain ⟨⟨s, hs_lt⟩, ⟨hext, _⟩, huniq_s⟩ := lem_prop_M_2 hM' u.2 hs
    let w := (nbrs G u.val).getD s 0
    have huw : w ∈ nbrs G u.val := list_getD_mem hs_lt 0
    have hw : w ∈ G.vertices := (mem_nbrs.mp huw).1
    have hidx : (nbrs G u.val).idxOf w = s := list_idxOf_getD (nodup_nbrs G u.val) hs_lt 0
    refine ⟨⟨w, hw⟩, ⟨huw, ?_⟩, ?_⟩
    · rw [portVert_eq_copyVert u.2 hs huw hs_lt hidx]
      have hport_ext : portVert hw (mem_nbrs_symm u.2 huw) = extPortVert u.2 s hs_lt :=
        Subtype.ext rfl
      rwa [hport_ext]
    · rintro w' ⟨huw', hadj'⟩
      apply Subtype.ext
      let s' := (nbrs G u.val).idxOf w'.val
      have hs'_lt : s' < (nbrs G u.val).length := list_idxOf_lt_length_of_mem huw'
      have hw'_eq : (nbrs G u.val).getD s' 0 = w'.val := list_getD_idxOf huw' 0
      have hext' : M'.Adj (copyVert u.2 hs s' hs'_lt) (extPortVert u.2 s' hs'_lt) := by
        rw [portVert_eq_copyVert u.2 hs huw' hs'_lt rfl] at hadj'
        have hport_ext : portVert w'.2 (mem_nbrs_symm u.2 huw') = extPortVert u.2 s' hs'_lt :=
          Subtype.ext (by rw [portVert_val, extPortVert_val, hw'_eq])
        rwa [hport_ext] at hadj'
      have hs_eq : s' = s :=
        congrArg Fin.val (huniq_s ⟨s', hs'_lt⟩
          ⟨hext', (split_gadget_determined_of_ext hM' u.2 hs hs'_lt hext').2⟩)
      rw [← hw'_eq, hs_eq]

private def liftDegDirEdge (G : Graph) (M : G.induced.Subgraph) (x y : ℕ) : Prop :=
  (∃ (u w : { v // v ∈ G.vertices }), w.val ∈ nbrs G u.val ∧
    M.Adj u w ∧ x = portV G u.val w.val ∧ y = portV G w.val u.val) ∨
  (∃ (v : ℕ) (hv : v ∈ G.vertices), isSplitVert G v = true ∧
    ∃ (t s : ℕ) (_ : t < (nbrs G v).length - 1) (hs_lt : s < (nbrs G v).length),
      t < s ∧ M.Adj ⟨v, hv⟩ ⟨(nbrs G v).getD s 0, (mem_nbrs.mp (list_getD_mem hs_lt 0)).1⟩ ∧
      x = copyV v t ∧ y = connV v t) ∨
  (∃ (v : ℕ) (hv : v ∈ G.vertices), isSplitVert G v = true ∧
    ∃ (t s : ℕ) (_ : t < (nbrs G v).length - 1) (hs_lt : s < (nbrs G v).length),
      s ≤ t ∧ M.Adj ⟨v, hv⟩ ⟨(nbrs G v).getD s 0, (mem_nbrs.mp (list_getD_mem hs_lt 0)).1⟩ ∧
      x = connV v t ∧ y = copyV v (t + 1))

/-- Lift $\phi(M)$ of a subgraph `M` of `G.induced` to `(deg5To3Graph G).induced`
(`arXiv.tex:465-477`). -/
def liftDegPM (G : Graph) (M : G.induced.Subgraph) : (deg5To3Graph G).induced.Subgraph where
  verts := Set.univ
  Adj a b := liftDegDirEdge G M a.val b.val ∨ liftDegDirEdge G M b.val a.val
  adj_sub := by
    have hdir : ∀ {a b : { z // z ∈ (deg5To3Graph G).vertices }},
        liftDegDirEdge G M a.val b.val → (deg5To3Graph G).induced.Adj a b := by
      rintro a b (⟨u, w, huw, _, hx, hy⟩ | ⟨v, hv, hs, t, _, ht, _, _, _, hx, hy⟩ |
          ⟨v, hv, hs, t, _, ht, _, _, _, hx, hy⟩)
      · have ha : a = portVert u.2 huw := Subtype.ext hx
        have hb : b = portVert w.2 (mem_nbrs_symm u.2 huw) := Subtype.ext hy
        rw [ha, hb]
        exact deg5To3Graph_adj_portV u.2 huw
      · have hb : b = connVert hv hs t ht := Subtype.ext hy
        rw [hb]
        exact ((deg5To3Graph_adj_connV hv hs ht).mpr (Or.inl hx)).symm
      · have ha : a = connVert hv hs t ht := Subtype.ext hx
        rw [ha]
        exact (deg5To3Graph_adj_connV hv hs ht).mpr (Or.inr hy)
    intro a b h
    rcases h with h1 | h2
    · exact hdir h1
    · exact (hdir h2).symm
  edge_vert := fun _ ↦ Set.mem_univ _
  symm := ⟨fun _ _ h ↦ h.symm⟩

private theorem liftDegPM_adj_portVert {G : Graph} {M : G.induced.Subgraph}
    {u w : { v // v ∈ G.vertices }} (huw : w.val ∈ nbrs G u.val) :
    (liftDegPM G M).Adj (portVert u.2 huw) (portVert w.2 (mem_nbrs_symm u.2 huw)) ↔
      M.Adj u w := by
  have hwu := mem_nbrs_symm u.2 huw
  have hm1 := portV_mod_ten_le_five huw
  have hm2 := portV_mod_ten_le_five hwu
  constructor
  · rintro ((⟨u', w', huw', hadj, hx, hy⟩ | ⟨v, _, hs, t, _, _, _, _, _, _, hy⟩ |
          ⟨v, _, hs, t, _, _, _, _, _, hx, _⟩) |
        (⟨u', w', huw', hadj, hx, hy⟩ | ⟨v, _, hs, t, _, _, _, _, _, _, hx⟩ |
          ⟨v, _, hs, t, _, _, _, _, _, hy, _⟩))
    · rw [portVert_val] at hx hy
      have h1 := congrArg (· / 10) hx
      rw [portV_div_ten huw, portV_div_ten huw'] at h1
      have h2 := congrArg (· / 10) hy
      rw [portV_div_ten hwu, portV_div_ten (mem_nbrs_symm u'.2 huw')] at h2
      rwa [Subtype.ext h1, Subtype.ext h2]
    · have hd := (isSplitVert_eq_true_iff.mp hs).2
      rw [portVert_val] at hy; rw [hy] at hm2; dsimp [connV] at hm2; omega
    · have hd := (isSplitVert_eq_true_iff.mp hs).2
      rw [portVert_val] at hx; rw [hx] at hm1; dsimp [connV] at hm1; omega
    · rw [portVert_val] at hx hy
      have h1 := congrArg (· / 10) hx
      rw [portV_div_ten hwu, portV_div_ten huw'] at h1
      have h2 := congrArg (· / 10) hy
      rw [portV_div_ten huw, portV_div_ten (mem_nbrs_symm u'.2 huw')] at h2
      exact M.adj_symm (by rwa [Subtype.ext h1, Subtype.ext h2])
    · have hd := (isSplitVert_eq_true_iff.mp hs).2
      rw [portVert_val] at hx; rw [hx] at hm1; dsimp [connV] at hm1; omega
    · have hd := (isSplitVert_eq_true_iff.mp hs).2
      rw [portVert_val] at hy; rw [hy] at hm2; dsimp [connV] at hm2; omega
  · intro hadj
    exact Or.inl (Or.inl ⟨u, w, huw, hadj, rfl, rfl⟩)

theorem isPerfectMatching_liftDegPM {G : Graph} {M : G.induced.Subgraph}
    (hM : M.IsPerfectMatching) :
    (liftDegPM G M).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  rcases mem_deg5To3Graph_vertices.mp x.2 with
      ⟨v, hv, hs, hx⟩ | ⟨v, hv, hs, ⟨r, hr_lt, hx⟩ | ⟨t, ht_lt, hx⟩⟩
  · have hx_eq : x = unsplitVert hv hs := Subtype.ext hx
    rw [hx_eq]
    obtain ⟨w, hvw_M, huniq_M⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨v, hv⟩
    have hvw_nbr : w.val ∈ nbrs G v := (mem_nbrs_iff_adj hv).mpr ⟨w.2, M.adj_sub hvw_M⟩
    refine ⟨portVert w.2 (mem_nbrs_symm hv hvw_nbr), ?_, ?_⟩
    · rw [← portVert_eq_unsplitVert hv hs hvw_nbr]
      exact (liftDegPM_adj_portVert (u := ⟨v, hv⟩) (w := w) hvw_nbr).mpr hvw_M
    · intro y hy
      obtain ⟨w', hvw'_nbr, hy_eq⟩ :=
        (deg5To3Graph_adj_unsplitV hv hs).mp ((liftDegPM G M).adj_sub hy)
      have hw' : w' ∈ G.vertices := (mem_nbrs.mp hvw'_nbr).1
      have hy_port : y = portVert hw' (mem_nbrs_symm hv hvw'_nbr) := Subtype.ext hy_eq
      rw [← portVert_eq_unsplitVert hv hs hvw'_nbr, hy_port] at hy
      have hM_w' := (liftDegPM_adj_portVert (u := ⟨v, hv⟩) (w := ⟨w', hw'⟩) hvw'_nbr).mp hy
      have hw'_eq : (⟨w', hw'⟩ : { z // z ∈ G.vertices }) = w := huniq_M _ hM_w'
      have hw'_val : w' = w.val := congrArg Subtype.val hw'_eq
      apply Subtype.ext
      rw [hy_eq, portVert_val, hw'_val]
  · have hx_eq : x = copyVert hv hs r hr_lt := Subtype.ext hx
    rw [hx_eq]
    have hd := (isSplitVert_eq_true_iff.mp hs).2
    obtain ⟨w, hvw_M, huniq_M⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨v, hv⟩
    have hvw_nbr : w.val ∈ nbrs G v := (mem_nbrs_iff_adj hv).mpr ⟨w.2, M.adj_sub hvw_M⟩
    let s := (nbrs G v).idxOf w.val
    have hs_lt : s < (nbrs G v).length := list_idxOf_lt_length_of_mem hvw_nbr
    have hw_get : (nbrs G v).getD s 0 = w.val := list_getD_idxOf hvw_nbr 0
    have hM_s : M.Adj ⟨v, hv⟩ ⟨(nbrs G v).getD s 0, (mem_nbrs.mp (list_getD_mem hs_lt 0)).1⟩ := by
      have hw_eq : (⟨(nbrs G v).getD s 0, (mem_nbrs.mp (list_getD_mem hs_lt 0)).1⟩ :
          { z // z ∈ G.vertices }) = w := Subtype.ext hw_get
      rwa [hw_eq]
    have hs_uniq : ∀ {s' : ℕ} (hs'_lt : s' < (nbrs G v).length),
        M.Adj ⟨v, hv⟩ ⟨(nbrs G v).getD s' 0, (mem_nbrs.mp (list_getD_mem hs'_lt 0)).1⟩ →
          s' = s := by
      intro s' hs'_lt hM_s'
      have hw'_eq := congrArg Subtype.val (huniq_M _ hM_s')
      dsimp only at hw'_eq
      have hidx := list_idxOf_getD (nodup_nbrs G v) hs'_lt 0
      rw [hw'_eq] at hidx
      exact hidx.symm
    have hnot_conn : ∀ {t' : ℕ} (ht' : t' < (nbrs G v).length - 1),
        (liftDegPM G M).Adj (copyVert hv hs r hr_lt) (connVert hv hs t' ht') →
          (r = t' ∧ t' < s) ∨ (r = t' + 1 ∧ s ≤ t') := by
      intro t' ht' hadj
      have hm_conn : ¬ connV v t' % 10 ≤ 5 := by dsimp [connV]; omega
      rcases hadj with ((⟨u', w', huw', _, _, hy⟩ |
            ⟨v', _, hs', t'', s', _, hs'_lt, hlt_s, hM_s', hx', hy'⟩ |
            ⟨_, _, hs', _, _, _, _, _, _, hx', _⟩) |
          (⟨u', w', huw', _, hx', _⟩ |
            ⟨_, _, hs', _, _, _, _, _, _, hx', _⟩ |
            ⟨v', _, hs', t'', s', _, hs'_lt, hle_s, hM_s', hx', hy'⟩))
      · exfalso; rw [connVert_val] at hy
        exact hm_conn (hy ▸ portV_mod_ten_le_five (mem_nbrs_symm u'.2 huw'))
      · have hd' := (isSplitVert_eq_true_iff.mp hs').2
        simp only [copyVert_val, connVert_val] at hx' hy'
        have hvv : v' = v := by dsimp [copyV] at hx'; omega
        subst hvv
        have hrt : r = t'' := by dsimp [copyV] at hx'; omega
        have htt : t' = t'' := by dsimp [connV] at hy'; omega
        have hss : s' = s := hs_uniq hs'_lt hM_s'
        exact Or.inl ⟨by omega, by omega⟩
      · have hd' := (isSplitVert_eq_true_iff.mp hs').2
        rw [copyVert_val] at hx'; dsimp [copyV, connV] at hx'; omega
      · exfalso; rw [connVert_val] at hx'
        exact hm_conn (hx' ▸ portV_mod_ten_le_five huw')
      · have hd' := (isSplitVert_eq_true_iff.mp hs').2
        rw [connVert_val] at hx'; dsimp [copyV, connV] at hx'; omega
      · have hd' := (isSplitVert_eq_true_iff.mp hs').2
        simp only [connVert_val, copyVert_val] at hx' hy'
        have hvv : v' = v := by dsimp [connV] at hx'; omega
        subst hvv
        have htt : t' = t'' := by dsimp [connV] at hx'; omega
        have hrt : r = t'' + 1 := by dsimp [copyV] at hy'; omega
        have hss : s' = s := hs_uniq hs'_lt hM_s'
        exact Or.inr ⟨by omega, by omega⟩
    have hext_iff : (liftDegPM G M).Adj (copyVert hv hs r hr_lt) (extPortVert hv r hr_lt) ↔
        r = s := by
      have hw_r : (nbrs G v).getD r 0 ∈ nbrs G v := list_getD_mem hr_lt 0
      have hidx_r : (nbrs G v).idxOf ((nbrs G v).getD r 0) = r :=
        list_idxOf_getD (nodup_nbrs G v) hr_lt 0
      rw [← portVert_eq_copyVert hv hs hw_r hr_lt hidx_r]
      have hport_ext : extPortVert hv r hr_lt =
          portVert ((mem_nbrs.mp hw_r).1) (mem_nbrs_symm hv hw_r) := rfl
      rw [hport_ext, liftDegPM_adj_portVert (u := ⟨v, hv⟩)
        (w := ⟨(nbrs G v).getD r 0, (mem_nbrs.mp hw_r).1⟩) hw_r]
      exact ⟨fun hM_r ↦ hs_uniq hr_lt hM_r, fun hrs ↦ hrs ▸ hM_s⟩
    rcases lt_trichotomy r s with hlt_rs | hrs_eq | hgt_rs
    · have hr_dm1 : r < (nbrs G v).length - 1 := by omega
      refine ⟨connVert hv hs r hr_dm1,
        Or.inl (Or.inr (Or.inl ⟨v, hv, hs, r, s, hr_dm1, hs_lt, hlt_rs, hM_s, rfl, rfl⟩)), ?_⟩
      intro y hy
      rcases (deg5To3Graph_adj_copyV hv hs hr_lt).mp ((liftDegPM G M).adj_sub hy) with
          hy_ext | ⟨hpos, hy_prev⟩ | ⟨_, hy_next⟩
      · exfalso
        have hy_eq : y = extPortVert hv r hr_lt := Subtype.ext hy_ext
        rw [hy_eq] at hy
        have := hext_iff.mp hy
        omega
      · exfalso
        have hy_eq : y = connVert hv hs (r - 1) (by omega) := Subtype.ext hy_prev
        rw [hy_eq] at hy
        rcases hnot_conn (by omega) hy with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
      · exact Subtype.ext hy_next
    · refine ⟨extPortVert hv r hr_lt, hext_iff.mpr hrs_eq, ?_⟩
      intro y hy
      rcases (deg5To3Graph_adj_copyV hv hs hr_lt).mp ((liftDegPM G M).adj_sub hy) with
          hy_ext | ⟨_, hy_prev⟩ | ⟨hlt', hy_next⟩
      · exact Subtype.ext hy_ext
      · exfalso
        have hy_eq : y = connVert hv hs (r - 1) (by omega) := Subtype.ext hy_prev
        rw [hy_eq] at hy
        rcases hnot_conn (by omega) hy with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
      · exfalso
        have hy_eq : y = connVert hv hs r (by omega) := Subtype.ext hy_next
        rw [hy_eq] at hy
        rcases hnot_conn (by omega) hy with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    · have hr_prev : r - 1 < (nbrs G v).length - 1 := by omega
      refine ⟨connVert hv hs (r - 1) hr_prev, Or.inr (Or.inr (Or.inr
        ⟨v, hv, hs, r - 1, s, hr_prev, hs_lt, by omega, hM_s, rfl, by
          rw [copyVert_val]; dsimp [copyV]; omega⟩)), ?_⟩
      intro y hy
      rcases (deg5To3Graph_adj_copyV hv hs hr_lt).mp ((liftDegPM G M).adj_sub hy) with
          hy_ext | ⟨_, hy_prev⟩ | ⟨_, hy_next⟩
      · exfalso
        have hy_eq : y = extPortVert hv r hr_lt := Subtype.ext hy_ext
        rw [hy_eq] at hy
        have := hext_iff.mp hy
        omega
      · exact Subtype.ext hy_prev
      · exfalso
        have hy_eq : y = connVert hv hs r (by omega) := Subtype.ext hy_next
        rw [hy_eq] at hy
        rcases hnot_conn (by omega) hy with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  · have hx_eq : x = connVert hv hs t ht_lt := Subtype.ext hx
    rw [hx_eq]
    have hd := (isSplitVert_eq_true_iff.mp hs).2
    obtain ⟨w, hvw_M, huniq_M⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨v, hv⟩
    have hvw_nbr : w.val ∈ nbrs G v := (mem_nbrs_iff_adj hv).mpr ⟨w.2, M.adj_sub hvw_M⟩
    let s := (nbrs G v).idxOf w.val
    have hs_lt : s < (nbrs G v).length := list_idxOf_lt_length_of_mem hvw_nbr
    have hw_get : (nbrs G v).getD s 0 = w.val := list_getD_idxOf hvw_nbr 0
    have hM_s : M.Adj ⟨v, hv⟩ ⟨(nbrs G v).getD s 0, (mem_nbrs.mp (list_getD_mem hs_lt 0)).1⟩ := by
      have hw_eq : (⟨(nbrs G v).getD s 0, (mem_nbrs.mp (list_getD_mem hs_lt 0)).1⟩ :
          { z // z ∈ G.vertices }) = w := Subtype.ext hw_get
      rwa [hw_eq]
    have hs_uniq : ∀ {s' : ℕ} (hs'_lt : s' < (nbrs G v).length),
        M.Adj ⟨v, hv⟩ ⟨(nbrs G v).getD s' 0, (mem_nbrs.mp (list_getD_mem hs'_lt 0)).1⟩ →
          s' = s := by
      intro s' hs'_lt hM_s'
      have hw'_eq := congrArg Subtype.val (huniq_M _ hM_s')
      dsimp only at hw'_eq
      have hidx := list_idxOf_getD (nodup_nbrs G v) hs'_lt 0
      rw [hw'_eq] at hidx
      exact hidx.symm
    have hconn_left : (liftDegPM G M).Adj (connVert hv hs t ht_lt)
        (copyVert hv hs t (by omega)) → t < s := by
      intro hadj
      have hm_conn : ¬ connV v t % 10 ≤ 5 := by dsimp [connV]; omega
      rcases hadj with ((⟨u', _, huw', _, hx', _⟩ | ⟨_, _, hs', _, _, _, _, _, _, hx', _⟩ |
            ⟨v', _, hs', t', _, _, _, _, _, hx', hy'⟩) |
          (⟨u', w', huw', _, _, hy'⟩ | ⟨v', _, hs', t', s', _, hs'_lt, hlt_s, hM_s', hx', hy'⟩ |
            ⟨_, _, hs', _, _, _, _, _, _, _, hy'⟩))
      · exfalso; rw [connVert_val] at hx'; exact hm_conn (hx' ▸ portV_mod_ten_le_five huw')
      · have hd' := (isSplitVert_eq_true_iff.mp hs').2
        rw [connVert_val] at hx'; dsimp [connV, copyV] at hx'; omega
      · have hd' := (isSplitVert_eq_true_iff.mp hs').2
        simp only [connVert_val, copyVert_val] at hx' hy'
        have hvv : v' = v := by dsimp [connV] at hx'; omega
        subst hvv
        dsimp [connV, copyV] at hx' hy'; omega
      · exfalso; rw [connVert_val] at hy'
        exact hm_conn (hy' ▸ portV_mod_ten_le_five (mem_nbrs_symm u'.2 huw'))
      · have hd' := (isSplitVert_eq_true_iff.mp hs').2
        simp only [connVert_val, copyVert_val] at hy' hx'
        have hvv : v' = v := by dsimp [connV] at hy'; omega
        subst hvv
        have htt : t = t' := by dsimp [connV] at hy'; omega
        have hss : s' = s := hs_uniq hs'_lt hM_s'
        omega
      · have hd' := (isSplitVert_eq_true_iff.mp hs').2
        rw [connVert_val] at hy'; dsimp [connV, copyV] at hy'; omega
    have hconn_right : (liftDegPM G M).Adj (connVert hv hs t ht_lt)
        (copyVert hv hs (t + 1) (by omega)) → s ≤ t := by
      intro hadj
      have hm_conn : ¬ connV v t % 10 ≤ 5 := by dsimp [connV]; omega
      rcases hadj with ((⟨u', _, huw', _, hx', _⟩ | ⟨_, _, hs', _, _, _, _, _, _, hx', _⟩ |
            ⟨v', _, hs', t', s', _, hs'_lt, hle_s, hM_s', hx', hy'⟩) |
          (⟨u', w', huw', _, _, hy'⟩ | ⟨v', _, hs', t', _, _, _, _, _, hx', hy'⟩ |
            ⟨_, _, hs', _, _, _, _, _, _, _, hy'⟩))
      · exfalso; rw [connVert_val] at hx'; exact hm_conn (hx' ▸ portV_mod_ten_le_five huw')
      · have hd' := (isSplitVert_eq_true_iff.mp hs').2
        rw [connVert_val] at hx'; dsimp [connV, copyV] at hx'; omega
      · have hd' := (isSplitVert_eq_true_iff.mp hs').2
        simp only [connVert_val, copyVert_val] at hx' hy'
        have hvv : v' = v := by dsimp [connV] at hx'; omega
        subst hvv
        have htt : t = t' := by dsimp [connV] at hx'; omega
        have hss : s' = s := hs_uniq hs'_lt hM_s'
        omega
      · exfalso; rw [connVert_val] at hy'
        exact hm_conn (hy' ▸ portV_mod_ten_le_five (mem_nbrs_symm u'.2 huw'))
      · have hd' := (isSplitVert_eq_true_iff.mp hs').2
        simp only [connVert_val, copyVert_val] at hy' hx'
        have hvv : v' = v := by dsimp [connV] at hy'; omega
        subst hvv
        dsimp [connV, copyV] at hx' hy'; omega
      · have hd' := (isSplitVert_eq_true_iff.mp hs').2
        rw [connVert_val] at hy'; dsimp [connV, copyV] at hy'; omega
    rcases lt_or_ge t s with hlt_ts | hge_ts
    · refine ⟨copyVert hv hs t (by omega),
        Or.inr (Or.inr (Or.inl ⟨v, hv, hs, t, s, ht_lt, hs_lt, hlt_ts, hM_s, rfl, rfl⟩)), ?_⟩
      intro y hy
      rcases (deg5To3Graph_adj_connV hv hs ht_lt).mp ((liftDegPM G M).adj_sub hy) with hy1 | hy2
      · exact Subtype.ext hy1
      · exfalso
        have hy_eq : y = copyVert hv hs (t + 1) (by omega) := Subtype.ext hy2
        rw [hy_eq] at hy
        have := hconn_right hy
        omega
    · refine ⟨copyVert hv hs (t + 1) (by omega),
        Or.inl (Or.inr (Or.inr ⟨v, hv, hs, t, s, ht_lt, hs_lt, hge_ts, hM_s, rfl, rfl⟩)), ?_⟩
      intro y hy
      rcases (deg5To3Graph_adj_connV hv hs ht_lt).mp ((liftDegPM G M).adj_sub hy) with hy1 | hy2
      · exfalso
        have hy_eq : y = copyVert hv hs t (by omega) := Subtype.ext hy1
        rw [hy_eq] at hy
        have := hconn_left hy
        omega
      · exact Subtype.ext hy2

theorem projDegPM_liftDegPM {G : Graph} {M : G.induced.Subgraph} (hM : M.IsPerfectMatching) :
    projDegPM G (liftDegPM G M) = M := by
  refine PaperLib.SimpleGraph.eq_of_isPerfectMatching_of_edgeSet_subset
    (isPerfectMatching_projDegPM (isPerfectMatching_liftDegPM hM)) hM ?_
  intro e he
  induction e using Sym2.ind with
  | _ u w =>
    obtain ⟨huw, hadj⟩ := projDegPM_adj.mp he
    exact (liftDegPM_adj_portVert huw).mp hadj

theorem liftDegPM_projDegPM {G : Graph} {M' : (deg5To3Graph G).induced.Subgraph}
    (hM' : M'.IsPerfectMatching) :
    liftDegPM G (projDegPM G M') = M' := by
  refine PaperLib.SimpleGraph.eq_of_isPerfectMatching_of_edgeSet_subset
    (isPerfectMatching_liftDegPM (isPerfectMatching_projDegPM hM')) hM' ?_
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have hdir : ∀ {x y : { z // z ∈ (deg5To3Graph G).vertices }},
        liftDegDirEdge G (projDegPM G M') x.val y.val → M'.Adj x y := by
      rintro x y (⟨u, w, huw, hproj, hx, hy⟩ |
          ⟨v, hv, hs, t, s, ht, hs_lt, hlt_ts, hproj, hx, hy⟩ |
          ⟨v, hv, hs, t, s, ht, hs_lt, hge_ts, hproj, hx, hy⟩)
      · obtain ⟨huw', hadj⟩ := projDegPM_adj.mp hproj
        have hx_eq : x = portVert u.2 huw' := Subtype.ext hx
        have hy_eq : y = portVert w.2 (mem_nbrs_symm u.2 huw') := Subtype.ext hy
        rw [hx_eq, hy_eq]
        exact hadj
      · obtain ⟨huw, hadj⟩ := projDegPM_adj.mp hproj
        have hidx : (nbrs G v).idxOf ((nbrs G v).getD s 0) = s :=
          list_idxOf_getD (nodup_nbrs G v) hs_lt 0
        rw [portVert_eq_copyVert hv hs huw hs_lt hidx] at hadj
        have hL := ((split_gadget_determined_of_ext hM' hv hs hs_lt hadj).2 t ht).1.mpr hlt_ts
        have hx_eq : x = copyVert hv hs t (by omega) := Subtype.ext hx
        have hy_eq : y = connVert hv hs t ht := Subtype.ext hy
        rw [hx_eq, hy_eq]
        exact hL
      · obtain ⟨huw, hadj⟩ := projDegPM_adj.mp hproj
        have hidx : (nbrs G v).idxOf ((nbrs G v).getD s 0) = s :=
          list_idxOf_getD (nodup_nbrs G v) hs_lt 0
        rw [portVert_eq_copyVert hv hs huw hs_lt hidx] at hadj
        have hR := ((split_gadget_determined_of_ext hM' hv hs hs_lt hadj).2 t ht).2.mpr hge_ts
        have hx_eq : x = connVert hv hs t ht := Subtype.ext hx
        have hy_eq : y = copyVert hv hs (t + 1) (by omega) := Subtype.ext hy
        rw [hx_eq, hy_eq]
        exact hR
    rcases he with h1 | h2
    · exact hdir h1
    · exact M'.adj_symm (hdir h2)

/-- **Lemma 9** (`\label{lem:one_to_one_ch4}`, `arXiv.tex:453-455`): one-to-one correspondence
between the perfect matchings of `G` and the perfect matchings of `G' = deg5To3Graph G`. -/
def lem_one_to_one_ch4 (G : Graph) :
    { M : G.induced.Subgraph // M.IsPerfectMatching } ≃
      { M' : (deg5To3Graph G).induced.Subgraph // M'.IsPerfectMatching } where
  toFun M := ⟨liftDegPM G M.1, isPerfectMatching_liftDegPM M.2⟩
  invFun M' := ⟨projDegPM G M'.1, isPerfectMatching_projDegPM M'.2⟩
  left_inv M := Subtype.ext (projDegPM_liftDegPM M.2)
  right_inv M' := Subtype.ext (liftDegPM_projDegPM M'.2)

/-! ### Corollary 1: Local singleton replacement in forcing sets (`arXiv.tex:485-494`) -/

/-- Edge set $E(G'_{v_i})$ of the transformed local subgraph $G'_{v_i}$ associated with a split
vertex `v` (`arXiv.tex:398-402, 487-488`), consisting of all edges of `deg5To3Graph G` incident to
a copy or connector vertex of `v`. -/
def gadgetEdgeSet (G : Graph) {v : ℕ} (_ : v ∈ G.vertices) (_ : isSplitVert G v = true) :
    Set (Sym2 { z // z ∈ (deg5To3Graph G).vertices }) :=
  { e ∈ (deg5To3Graph G).induced.edgeSet | ∃ x ∈ e, x.val / 10 = v }

/-- Membership characterization for `gadgetEdgeSet`. -/
theorem mem_gadgetEdgeSet_iff {G : Graph} {v : ℕ} {hv : v ∈ G.vertices}
    {hs : isSplitVert G v = true} {e : Sym2 { z // z ∈ (deg5To3Graph G).vertices }} :
    e ∈ gadgetEdgeSet G hv hs ↔
      e ∈ (deg5To3Graph G).induced.edgeSet ∧ ∃ x ∈ e, x.val / 10 = v := by
  rfl

private theorem mem_gadgetEdgeSet_pm_eq {G : Graph}
    {M₁' M₂' : (deg5To3Graph G).induced.Subgraph}
    (hM₁' : M₁'.IsPerfectMatching) (hM₂' : M₂'.IsPerfectMatching)
    {v s : ℕ} (hv : v ∈ G.vertices) (hs : isSplitVert G v = true)
    (hs_lt : s < (nbrs G v).length)
    (hext₁ : M₁'.Adj (copyVert hv hs s hs_lt) (extPortVert hv s hs_lt))
    (hext₂ : M₂'.Adj (copyVert hv hs s hs_lt) (extPortVert hv s hs_lt))
    {e : Sym2 { z // z ∈ (deg5To3Graph G).vertices }}
    (he : e ∈ gadgetEdgeSet G hv hs) :
    e ∈ M₁'.edgeSet ↔ e ∈ M₂'.edgeSet := by
  have hd := (isSplitVert_eq_true_iff.mp hs).2
  obtain ⟨hdet₁_ext, hdet₁_int⟩ := split_gadget_determined_of_ext hM₁' hv hs hs_lt hext₁
  obtain ⟨hdet₂_ext, hdet₂_int⟩ := split_gadget_determined_of_ext hM₂' hv hs hs_lt hext₂
  have hvertex_iff : ∀ {x y : { z // z ∈ (deg5To3Graph G).vertices }},
      (deg5To3Graph G).induced.Adj x y → x.val / 10 = v →
        (M₁'.Adj x y ↔ M₂'.Adj x y) := by
    intro x y hadj hdiv
    rcases mem_deg5To3Graph_vertices.mp x.2 with
        ⟨v', _, hs', hx⟩ | ⟨v', _, hs', ⟨r, hr_lt, hx⟩ | ⟨t, ht_lt, hx⟩⟩
    · have hvv : v' = v := by rw [hx] at hdiv; dsimp [unsplitV] at hdiv; omega
      subst hvv; rw [hs] at hs'; cases hs'
    · have hd' := (isSplitVert_eq_true_iff.mp hs').2
      have hvv : v' = v := by rw [hx] at hdiv; dsimp [copyV] at hdiv; omega
      subst v'
      have hx_eq : x = copyVert hv hs r hr_lt := Subtype.ext hx
      rw [hx_eq] at hadj ⊢
      rcases (deg5To3Graph_adj_copyV hv hs hr_lt).mp hadj with
          hy_ext | ⟨hpos, hy_prev⟩ | ⟨hlt', hy_next⟩
      · have hy_eq : y = extPortVert hv r hr_lt := Subtype.ext hy_ext
        rw [hy_eq]
        by_cases hrs : r = s
        · subst hrs
          exact iff_of_true hext₁ hext₂
        · exact iff_of_false (hdet₁_ext r hr_lt hrs) (hdet₂_ext r hr_lt hrs)
      · have ht_prev : r - 1 < (nbrs G v).length - 1 := by omega
        have hy_eq : y = connVert hv hs (r - 1) ht_prev := Subtype.ext hy_prev
        rw [hy_eq]
        have hr_eq : copyVert hv hs r hr_lt = copyVert hv hs (r - 1 + 1) (by omega) :=
          copyVert_eq hv hs hr_lt (by omega) (by omega)
        rw [hr_eq]
        exact ⟨fun h ↦ M₂'.adj_symm (((hdet₂_int (r - 1) ht_prev).2).mpr
            (((hdet₁_int (r - 1) ht_prev).2).mp (M₁'.adj_symm h))),
          fun h ↦ M₁'.adj_symm (((hdet₁_int (r - 1) ht_prev).2).mpr
            (((hdet₂_int (r - 1) ht_prev).2).mp (M₂'.adj_symm h)))⟩
      · have ht_next : r < (nbrs G v).length - 1 := by omega
        have hy_eq : y = connVert hv hs r ht_next := Subtype.ext hy_next
        rw [hy_eq]
        exact (hdet₁_int r ht_next).1.trans (hdet₂_int r ht_next).1.symm
    · have hd' := (isSplitVert_eq_true_iff.mp hs').2
      have hvv : v' = v := by rw [hx] at hdiv; dsimp [connV] at hdiv; omega
      subst v'
      have hx_eq : x = connVert hv hs t ht_lt := Subtype.ext hx
      rw [hx_eq] at hadj ⊢
      rcases (deg5To3Graph_adj_connV hv hs ht_lt).mp hadj with hy1 | hy2
      · have hy_eq : y = copyVert hv hs t (by omega) := Subtype.ext hy1
        rw [hy_eq]
        exact ⟨fun h ↦ M₂'.adj_symm (((hdet₂_int t ht_lt).1).mpr
            (((hdet₁_int t ht_lt).1).mp (M₁'.adj_symm h))),
          fun h ↦ M₁'.adj_symm (((hdet₁_int t ht_lt).1).mpr
            (((hdet₂_int t ht_lt).1).mp (M₂'.adj_symm h)))⟩
      · have hy_eq : y = copyVert hv hs (t + 1) (by omega) := Subtype.ext hy2
        rw [hy_eq]
        exact (hdet₁_int t ht_lt).2.trans (hdet₂_int t ht_lt).2.symm
  obtain ⟨hed, z, hz_mem, hz_div⟩ := he
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet] at hed
    rcases Sym2.mem_iff.mp hz_mem with rfl | rfl
    · exact hvertex_iff hed hz_div
    · exact ⟨fun h ↦ M₂'.adj_symm ((hvertex_iff hed.symm hz_div).mp (M₁'.adj_symm h)),
        fun h ↦ M₁'.adj_symm ((hvertex_iff hed.symm hz_div).mpr (M₂'.adj_symm h))⟩

/-- **Corollary 1** (`\label{cor:forcingset}`, `arXiv.tex:485-489`): for any perfect matching `M'`
of `G' = deg5To3Graph G`, any forcing set `F` of `M'`, and any split vertex `v` such that
`F ∩ E(G'_v)` is nonempty, there exists a subset `F_v ⊆ E(G'_v)` of size `1` such that
`(F \ E(G'_v)) ∪ F_v` is also a forcing set of `M'` (of size at most `F.ncard`). -/
theorem cor_forcingset {G : Graph} {M' : (deg5To3Graph G).induced.Subgraph}
    {F : Set (Sym2 { z // z ∈ (deg5To3Graph G).vertices })}
    (hF : IsForcingSet (deg5To3Graph G).induced M' F)
    {v : ℕ} (hv : v ∈ G.vertices) (hs : isSplitVert G v = true)
    (hne : (F ∩ gadgetEdgeSet G hv hs).Nonempty) :
    ∃ F_v : Set (Sym2 { z // z ∈ (deg5To3Graph G).vertices }),
      F_v ⊆ gadgetEdgeSet G hv hs ∧ F_v.ncard = 1 ∧
      IsForcingSet (deg5To3Graph G).induced M' ((F \ gadgetEdgeSet G hv hs) ∪ F_v) ∧
      ((F \ gadgetEdgeSet G hv hs) ∪ F_v).ncard ≤ F.ncard := by
  have hM' : M'.IsPerfectMatching := hF.isPerfectMatching
  obtain ⟨⟨s, hs_lt⟩, ⟨hext, _⟩, -⟩ := lem_prop_M_2 hM' hv hs
  let e_vs : Sym2 { z // z ∈ (deg5To3Graph G).vertices } :=
    s(copyVert hv hs s hs_lt, extPortVert hv s hs_lt)
  have he_vs_gad : e_vs ∈ gadgetEdgeSet G hv hs := by
    refine ⟨M'.adj_sub hext, copyVert hv hs s hs_lt, Sym2.mem_mk_left _ _, ?_⟩
    have hd := (isSplitVert_eq_true_iff.mp hs).2
    rw [copyVert_val]; dsimp [copyV]; omega
  refine ⟨{e_vs}, Set.singleton_subset_iff.mpr he_vs_gad, Set.ncard_singleton e_vs, ?_, ?_⟩
  · refine (PaperLib.SimpleGraph.isForcingSet_iff).mpr ⟨hM', ?_, fun M'' hM'' hsub ↦ ?_⟩
    · exact Set.union_subset (Set.sdiff_subset.trans hF.subset_edgeSet)
        (Set.singleton_subset_iff.mpr hext)
    · have hext'' : M''.Adj (copyVert hv hs s hs_lt) (extPortVert hv s hs_lt) :=
        hsub (Or.inr (Set.mem_singleton e_vs))
      refine hF.eq_of_subset hM'' fun g hg ↦ ?_
      by_cases hgad : g ∈ gadgetEdgeSet G hv hs
      · exact (mem_gadgetEdgeSet_pm_eq hM' hM'' hv hs hs_lt hext hext'' hgad).mp
          (hF.subset_edgeSet hg)
      · exact hsub (Or.inl ⟨hg, hgad⟩)
  · have hfin_F : F.Finite := Set.toFinite F
    have hcard_union : ((F \ gadgetEdgeSet G hv hs) ∪ {e_vs}).ncard ≤
        (F \ gadgetEdgeSet G hv hs).ncard + ({e_vs} : Set _).ncard :=
      Set.ncard_union_le _ _
    rw [Set.ncard_singleton] at hcard_union
    have hpart : (F \ gadgetEdgeSet G hv hs).ncard + (F ∩ gadgetEdgeSet G hv hs).ncard =
      F.ncard := by
      have hu : (F \ gadgetEdgeSet G hv hs) ∪ (F ∩ gadgetEdgeSet G hv hs) = F :=
        Set.sdiff_union_inter F (gadgetEdgeSet G hv hs)
      have hdisj : Disjoint (F \ gadgetEdgeSet G hv hs) (F ∩ gadgetEdgeSet G hv hs) :=
        Set.disjoint_sdiff_inter
      have hsum := Set.ncard_union_eq hdisj (hfin_F.subset Set.sdiff_subset)
        (hfin_F.subset Set.inter_subset_left)
      rw [hu] at hsum
      exact hsum.symm
    have hpos : 1 ≤ (F ∩ gadgetEdgeSet G hv hs).ncard :=
      (Set.ncard_pos (hfin_F.subset Set.inter_subset_left)).mpr hne
    omega

/-! ### Lemma 10: Polynomial-time reduction from `ForcingPM` max-deg-5 to max-deg-3 -/

private theorem bool_ite_eq_ite_pm {α : Type*} (b : Bool) (t e : α)
    (i₁ i₂ : Decidable (b = true)) :
    @ite α (b = true) i₁ t e = @ite α (b = true) i₂ t e := by
  cases b <;> simp

/-- Polynomial-time transformation $(G, k) \mapsto (G', k)$ from `ForcingPMBipartiteMaxDeg 5` to
`ForcingPMBipartiteMaxDeg 3` (`arXiv.tex:501-505`). -/
def fpm5ToFpm3 (x : ForcingPMInstance) : ForcingPMInstance :=
  if decideMaxDegreeLe 5 x.graph then
    ⟨deg5To3Graph x.graph, x.bound⟩
  else
    ⟨⟨[0], []⟩, 0⟩

private theorem computableInPolyTime_fpm5ToFpm3 :
    ComputableInPolyTime fpm5ToFpm3 encForcingPMInstance encForcingPMInstance := by
  have hG : ComputableInPolyTime ForcingPMInstance.graph encForcingPMInstance encGraph :=
    encForcingPMInstance_graph_polyTime id'
  have hk : ComputableInPolyTime ForcingPMInstance.bound encForcingPMInstance encNat :=
    encForcingPMInstance_bound_polyTime id'
  have hcond : ComputableInPolyTime (fun x : ForcingPMInstance ↦ decideMaxDegreeLe 5 x.graph)
      encForcingPMInstance encBool :=
    (computableInPolyTime_decideMaxDegreeLe 5).comp hG
  have hG' : ComputableInPolyTime (fun x : ForcingPMInstance ↦ deg5To3Graph x.graph)
      encForcingPMInstance encGraph :=
    ComputableInPolyTime.comp' (f := deg5To3Graph) (g := ForcingPMInstance.graph)
      computableInPolyTime_deg5To3Graph hG
  have hyes : ComputableInPolyTime
      (fun x : ForcingPMInstance ↦ (⟨deg5To3Graph x.graph, x.bound⟩ : ForcingPMInstance))
      encForcingPMInstance encForcingPMInstance :=
    encForcingPMInstance_mk_polyTime hG' hk
  have hraw : ComputableInPolyTime
      (fun x : ForcingPMInstance ↦
        if decideMaxDegreeLe 5 x.graph then
          (⟨deg5To3Graph x.graph, x.bound⟩ : ForcingPMInstance)
        else
          ⟨⟨[0], []⟩, 0⟩)
      encForcingPMInstance encForcingPMInstance := by
    refine of_enc_eq (ite' hcond hyes (const ⟨⟨[0], []⟩, 0⟩))
      fun x ↦ congrArg encForcingPMInstance ?_
    exact bool_ite_eq_ite_pm _ _ _ _ _
  exact of_enc_eq hraw fun _ ↦ congrArg encForcingPMInstance rfl

private theorem fpm5ToFpm3_mem_iff (x : ForcingPMInstance) :
    fpm5ToFpm3 x ∈ ForcingPMBipartiteMaxDeg 3 ↔ x ∈ ForcingPMBipartiteMaxDeg 5 := by
  dsimp only [fpm5ToFpm3]
  by_cases hdeg_b : decideMaxDegreeLe 5 x.graph = true
  · rw [ite_eq_left hdeg_b]
    have hdeg5 : x.graph.induced.maxDegree ≤ 5 :=
      (decideMaxDegreeLe_eq_true_iff 5 x.graph).mp hdeg_b
    let G := x.graph
    let k := x.bound
    have hdeg3 : (deg5To3Graph G).induced.maxDegree ≤ 3 := deg5To3Graph_maxDegree_le_three hdeg5
    rw [mem_ForcingPMBipartiteMaxDeg_iff, mem_ForcingPMBipartiteMaxDeg_iff]
    dsimp only
    rw [deg5To3Graph_isBipartite_iff]
    refine ⟨fun ⟨hfpm', hbip, _⟩ ↦ ⟨?_, hbip, hdeg5⟩, fun ⟨hfpm, hbip, _⟩ ↦ ⟨?_, hbip, hdeg3⟩⟩
    · obtain ⟨M', F', hF', hF'k⟩ := mem_ForcingPM_iff.mp hfpm'
      have hM' : M'.IsPerfectMatching := hF'.isPerfectMatching
      let M := projDegPM G M'
      have hM : M.IsPerfectMatching := isPerfectMatching_projDegPM hM'
      have hM'_eq : M' = liftDegPM G M := (liftDegPM_projDegPM hM').symm
      classical
      let mMate : { v // v ∈ G.vertices } → { v // v ∈ G.vertices } := fun u ↦
        Classical.choose (Subgraph.isPerfectMatching_iff.mp hM u)
      have hmMate_adj : ∀ u, M.Adj u (mMate u) := fun u ↦
        (Classical.choose_spec (Subgraph.isPerfectMatching_iff.mp hM u)).1
      have hmMate_uniq : ∀ {u w}, M.Adj u w → w = mMate u := fun {u w} h ↦
        (Classical.choose_spec (Subgraph.isPerfectMatching_iff.mp hM u)).2 w h
      have hex_pair : ∀ z : F',
          ∃ p : { q // q ∈ (deg5To3Graph G).vertices } × { q // q ∈ (deg5To3Graph G).vertices },
            z.val = s(p.1, p.2) := by
        rintro ⟨g, _⟩
        induction g using Sym2.ind with
        | _ a b => exact ⟨(a, b), rfl⟩
      let mapEdge : F' → Sym2 { v // v ∈ G.vertices } := fun z ↦
        let p := Classical.choose (hex_pair z)
        let u : { v // v ∈ G.vertices } := ⟨p.1.val / 10, div_ten_mem_vertices p.1.2⟩
        s(u, mMate u)
      let F : Set (Sym2 { v // v ∈ G.vertices }) := Set.range mapEdge
      have hF_sub : F ⊆ M.edgeSet := by
        rintro _ ⟨z, rfl⟩
        exact hmMate_adj _
      have hF_card : F.ncard ≤ k := by
        have : Finite F' := Set.toFinite F'
        have hle : F.ncard ≤ F'.ncard := by
          dsimp [F]
          rw [← Set.image_univ]
          exact (Set.ncard_image_le Set.finite_univ).trans
            (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
        exact hle.trans hF'k
      refine mem_ForcingPM_iff.mpr ⟨M, F, (PaperLib.SimpleGraph.isForcingSet_iff).mpr
        ⟨hM, hF_sub, fun M₁ hM₁ hFM₁ ↦ ?_⟩, hF_card⟩
      have hF'_lift : F' ⊆ (liftDegPM G M₁).edgeSet := by
        intro g hg
        let z : F' := ⟨g, hg⟩
        let p := Classical.choose (hex_pair z)
        have hp_eq : g = s(p.1, p.2) := Classical.choose_spec (hex_pair z)
        have hgL : s(p.1, p.2) ∈ (liftDegPM G M).edgeSet :=
          hp_eq ▸ hM'_eq ▸ hF'.subset_edgeSet hg
        let u_z : { v // v ∈ G.vertices } := ⟨p.1.val / 10, div_ten_mem_vertices p.1.2⟩
        have hM₁_uz : M₁.Adj u_z (mMate u_z) := hFM₁ ⟨z, rfl⟩
        rw [hp_eq]
        rcases hgL with
            (⟨u, w, huw, hM_uw, hx, hy⟩ |
              ⟨v, hv, hs, t, s, ht, hs_lt, hlt_ts, hM_vs, hx, hy⟩ |
              ⟨v, hv, hs, t, s, ht, hs_lt, hge_ts, hM_vs, hx, hy⟩) |
            (⟨u, w, huw, hM_uw, hy, hx⟩ |
              ⟨v, hv, hs, t, s, ht, hs_lt, hlt_ts, hM_vs, hy, hx⟩ |
              ⟨v, hv, hs, t, s, ht, hs_lt, hge_ts, hM_vs, hy, hx⟩)
        · have huz_eq : u_z = u := Subtype.ext (by dsimp only [u_z]; rw [hx, portV_div_ten huw])
          have hw_eq : w = mMate u_z := by rw [huz_eq]; exact hmMate_uniq hM_uw
          have hM₁_uw : M₁.Adj u w := by rw [← huz_eq, hw_eq]; exact hM₁_uz
          exact Or.inl (Or.inl ⟨u, w, huw, hM₁_uw, hx, hy⟩)
        · have hd := (isSplitVert_eq_true_iff.mp hs).2
          have huz_eq : u_z = ⟨v, hv⟩ :=
            Subtype.ext (by dsimp only [u_z]; rw [hx]; dsimp [copyV]; omega)
          have hw_eq := hmMate_uniq hM_vs
          have hM₁_vs : M₁.Adj ⟨v, hv⟩
              ⟨(nbrs G v).getD s 0, (mem_nbrs.mp (list_getD_mem hs_lt 0)).1⟩ := by
            rw [hw_eq, ← huz_eq]; exact hM₁_uz
          exact Or.inl (Or.inr (Or.inl ⟨v, hv, hs, t, s, ht, hs_lt, hlt_ts, hM₁_vs, hx, hy⟩))
        · have hd := (isSplitVert_eq_true_iff.mp hs).2
          have huz_eq : u_z = ⟨v, hv⟩ :=
            Subtype.ext (by dsimp only [u_z]; rw [hx]; dsimp [connV]; omega)
          have hw_eq := hmMate_uniq hM_vs
          have hM₁_vs : M₁.Adj ⟨v, hv⟩
              ⟨(nbrs G v).getD s 0, (mem_nbrs.mp (list_getD_mem hs_lt 0)).1⟩ := by
            rw [hw_eq, ← huz_eq]; exact hM₁_uz
          exact Or.inl (Or.inr (Or.inr ⟨v, hv, hs, t, s, ht, hs_lt, hge_ts, hM₁_vs, hx, hy⟩))
        · have hwu := mem_nbrs_symm u.2 huw
          have huz_eq : u_z = w := Subtype.ext (by dsimp only [u_z]; rw [hx, portV_div_ten hwu])
          have hu_eq : u = mMate u_z := by rw [huz_eq]; exact hmMate_uniq (M.adj_symm hM_uw)
          have hM₁_uw : M₁.Adj u w := by rw [hu_eq, ← huz_eq]; exact M₁.adj_symm hM₁_uz
          exact Or.inr (Or.inl ⟨u, w, huw, hM₁_uw, hy, hx⟩)
        · have hd := (isSplitVert_eq_true_iff.mp hs).2
          have huz_eq : u_z = ⟨v, hv⟩ :=
            Subtype.ext (by dsimp only [u_z]; rw [hx]; dsimp [connV]; omega)
          have hw_eq := hmMate_uniq hM_vs
          have hM₁_vs : M₁.Adj ⟨v, hv⟩
              ⟨(nbrs G v).getD s 0, (mem_nbrs.mp (list_getD_mem hs_lt 0)).1⟩ := by
            rw [hw_eq, ← huz_eq]; exact hM₁_uz
          exact Or.inr (Or.inr (Or.inl ⟨v, hv, hs, t, s, ht, hs_lt, hlt_ts, hM₁_vs, hy, hx⟩))
        · have hd := (isSplitVert_eq_true_iff.mp hs).2
          have huz_eq : u_z = ⟨v, hv⟩ :=
            Subtype.ext (by dsimp only [u_z]; rw [hx]; dsimp [copyV]; omega)
          have hw_eq := hmMate_uniq hM_vs
          have hM₁_vs : M₁.Adj ⟨v, hv⟩
              ⟨(nbrs G v).getD s 0, (mem_nbrs.mp (list_getD_mem hs_lt 0)).1⟩ := by
            rw [hw_eq, ← huz_eq]; exact hM₁_uz
          exact Or.inr (Or.inr (Or.inr ⟨v, hv, hs, t, s, ht, hs_lt, hge_ts, hM₁_vs, hy, hx⟩))
      have hlift_eq : liftDegPM G M₁ = liftDegPM G M := by
        have := hF'.eq_of_subset (isPerfectMatching_liftDegPM hM₁) hF'_lift
        rwa [hM'_eq] at this
      have hproj_eq := congrArg (projDegPM G) hlift_eq
      rwa [projDegPM_liftDegPM hM₁, projDegPM_liftDegPM hM] at hproj_eq
    · obtain ⟨M, F, hF, hFk⟩ := mem_ForcingPM_iff.mp hfpm
      have hM : M.IsPerfectMatching := hF.isPerfectMatching
      let M' := liftDegPM G M
      have hM' : M'.IsPerfectMatching := isPerfectMatching_liftDegPM hM
      classical
      have hex_pair : ∀ z : F, ∃ p : { v // v ∈ G.vertices } × { v // v ∈ G.vertices },
          z.val = s(p.1, p.2) ∧ M.Adj p.1 p.2 := by
        rintro ⟨e, heF⟩
        have heM := hF.subset_edgeSet heF
        induction e using Sym2.ind with
        | _ u w => exact ⟨(u, w), rfl, heM⟩
      let embedEdge : F → Sym2 { q // q ∈ (deg5To3Graph G).vertices } := fun z ↦
        let p := Classical.choose (hex_pair z)
        have hM_p : M.Adj p.1 p.2 := (Classical.choose_spec (hex_pair z)).2
        have huw : p.2.val ∈ nbrs G p.1.val := (mem_nbrs_iff_adj p.1.2).mpr ⟨p.2.2, M.adj_sub hM_p⟩
        s(portVert p.1.2 huw, portVert p.2.2 (mem_nbrs_symm p.1.2 huw))
      let F' : Set (Sym2 { q // q ∈ (deg5To3Graph G).vertices }) := Set.range embedEdge
      have hF'_sub : F' ⊆ M'.edgeSet := by
        rintro _ ⟨z, rfl⟩
        let p := Classical.choose (hex_pair z)
        have hM_p : M.Adj p.1 p.2 := (Classical.choose_spec (hex_pair z)).2
        have huw : p.2.val ∈ nbrs G p.1.val := (mem_nbrs_iff_adj p.1.2).mpr ⟨p.2.2, M.adj_sub hM_p⟩
        exact (liftDegPM_adj_portVert huw).mpr hM_p
      have hF'_card : F'.ncard ≤ k := by
        have : Finite F := Set.toFinite F
        have hle : F'.ncard ≤ F.ncard := by
          dsimp [F']
          rw [← Set.image_univ]
          exact (Set.ncard_image_le Set.finite_univ).trans
            (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
        exact hle.trans hFk
      refine mem_ForcingPM_iff.mpr ⟨M', F', (PaperLib.SimpleGraph.isForcingSet_iff).mpr
        ⟨hM', hF'_sub, fun M'' hM'' hFM'' ↦ ?_⟩, hF'_card⟩
      have hF_proj : F ⊆ (projDegPM G M'').edgeSet := by
        intro e heF
        let z : F := ⟨e, heF⟩
        let p := Classical.choose (hex_pair z)
        have hp_eq : e = s(p.1, p.2) := (Classical.choose_spec (hex_pair z)).1
        have hM_p : M.Adj p.1 p.2 := (Classical.choose_spec (hex_pair z)).2
        have huw : p.2.val ∈ nbrs G p.1.val := (mem_nbrs_iff_adj p.1.2).mpr ⟨p.2.2, M.adj_sub hM_p⟩
        have hM''_p : M''.Adj (portVert p.1.2 huw) (portVert p.2.2 (mem_nbrs_symm p.1.2 huw)) :=
          hFM'' ⟨z, rfl⟩
        rw [hp_eq]
        exact projDegPM_adj.mpr ⟨huw, hM''_p⟩
      have hproj_eq : projDegPM G M'' = M :=
        hF.eq_of_subset (isPerfectMatching_projDegPM hM'') hF_proj
      have hlift_eq := congrArg (liftDegPM G) hproj_eq
      rwa [liftDegPM_projDegPM hM''] at hlift_eq
  · rw [ite_eq_right hdeg_b]
    refine iff_of_false ?_ ?_
    · intro hy
      obtain ⟨hfpm, _, _⟩ := mem_ForcingPMBipartiteMaxDeg_iff.mp hy
      obtain ⟨M, _, hF, _⟩ := mem_ForcingPM_iff.mp hfpm
      let v0 : { v // v ∈ (Graph.mk [0] []).vertices } := ⟨0, by simp⟩
      obtain ⟨u, hu, -⟩ := Subgraph.isPerfectMatching_iff.mp hF.isPerfectMatching v0
      have hadj := (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mp (M.adj_sub hu)
      rcases hadj.2 with h | h <;> nomatch h
    · intro hx
      obtain ⟨_, _, hdeg5⟩ := mem_ForcingPMBipartiteMaxDeg_iff.mp hx
      exact hdeg_b ((decideMaxDegreeLe_eq_true_iff 5 x.graph).mpr hdeg5)

/-- **Lemma 10** (`\label{FPM53_reduction}`, `arXiv.tex:496-498`): there exists a polynomial-time
reduction from `ForcingPM` on bipartite graphs of maximum degree at most `5` to `ForcingPM` on
bipartite graphs of maximum degree at most `3`. -/
theorem lem_FPM53_reduction :
    PolyTimeReducible encForcingPMInstance encForcingPMInstance
      (ForcingPMBipartiteMaxDeg 5) (ForcingPMBipartiteMaxDeg 3) :=
  ⟨fpm5ToFpm3, computableInPolyTime_fpm5ToFpm3, fun x ↦ (fpm5ToFpm3_mem_iff x).symm⟩

/-! ### Theorems 4 and 5: `NP`-completeness of `ForcingPM` and `Anti-ForcingPM` at max degree 3 -/

/-- **Theorem 4** (`\label{FPM_NPc}`, `arXiv.tex:530-532`): `ForcingPM` on bipartite graphs of
maximum degree at most `3` is `NP`-complete. -/
theorem thm_FPM_NPc :
    NPComplete encForcingPMInstance (ForcingPMBipartiteMaxDeg 3) :=
  ⟨ForcingPMBipartiteMaxDeg_mem_NP 3,
    ForcingPMBipartiteMaxDeg_five_npHard.trans lem_FPM53_reduction⟩

/-- **Theorem 5** (`\label{AFPM_NPc}`, `arXiv.tex:542-544`): `Anti-ForcingPM` on bipartite graphs
of maximum degree at most `3` is `NP`-complete. -/
theorem thm_AFPM_NPc :
    NPComplete encForcingPMInstance (AntiForcingPMBipartiteMaxDeg 3) :=
  ⟨AntiForcingPMBipartiteMaxDeg_mem_NP 3,
    thm_FPM_NPc.2.trans (polyTimeReducible_FPM_AFPM_bipartiteMaxDeg (by decide : 2 ≤ 3))⟩

end Papers.arxiv_2608_18617
