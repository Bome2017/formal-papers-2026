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

public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.Domination
public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.GrundyDomination
public import Papers.arxiv_2608_21225.CutDecomposition
public import Papers.arxiv_2608_21225.ExtremeGames

/-!
# Domination Game and Total Domination Game Bounds on Sierpiński Graphs

Upper and lower bounds for the domination game ($\gamma_{\mathrm{g}}$, $\gamma_{\mathrm{g}}'$) and
total domination game ($\gamma_{\mathrm{tg}}$, $\gamma_{\mathrm{tg}}'$) on classical Sierpiński
graphs $S_p^n = ((⊤ : \mathrm{SimpleGraph}\;(\mathrm{Fin}\;p)).\mathrm{sierpinskiGraph}\;n)$:
classical $2\gamma - 1$ and $1/2$-bounds ($p \ge 3$, $n \ge 1$); main bounds
$(2p - 3)p^{n-2} \le \gamma_{\mathrm{g}}(S_p^n), \gamma_{\mathrm{g}}'(S_p^n) \le (2p - 2)p^{n-2}$,
rational order fractions, and the $S_3^4$ benchmark ($[27, 36]$); and total domination game
bounds, $n = 1$ and odd-$p$ boundary witnesses, and rational scale comparisons of
$\gamma_{\mathrm{t}}$, $\gamma_{\mathrm{tg}}$, and $\gamma_{\mathrm{gr}}^{\mathrm{t}}$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2608_21225`.

- **Classical and $1/2$-bounds**:
  `Papers.arxiv_2608_21225.gameDominationNumber_sierpinskiGraph_le_two_mul_div_sub_one`,
  `Papers.arxiv_2608_21225.isTraceable_sierpinskiGraph`,
  `Papers.arxiv_2608_21225.gameDominationNumber_sierpinskiGraph_le_pow_add_one_div_two`,
  `Papers.arxiv_2608_21225.gameDominationNumber_sierpinskiGraph_le_half_card`.
- **Domination game bounds (Theorem 3.3 and $S_3^4$ benchmark)**:
  `Papers.arxiv_2608_21225.gameDominationNumberFrom_sierpinskiGraph_two_le_sierpinskiGamma`,
`Papers.arxiv_2608_21225.stallerGameDominationNumberFrom_sierpinskiGraph_two_le_sierpinskiGamma`,
  `Papers.arxiv_2608_21225.gameDominationNumber_sierpinskiGraph_two_le`,
  `Papers.arxiv_2608_21225.stallerGameDominationNumber_sierpinskiGraph_two_le`,
  `Papers.arxiv_2608_21225.gameDominationNumber_sierpinskiGraph_ge`,
  `Papers.arxiv_2608_21225.stallerGameDominationNumber_sierpinskiGraph_ge`,
  `Papers.arxiv_2608_21225.gameDominationNumber_sierpinskiGraph_le`,
  `Papers.arxiv_2608_21225.stallerGameDominationNumber_sierpinskiGraph_le`,
  `Papers.arxiv_2608_21225.gameDominationNumber_sierpinskiGraph_bounds`,
  `Papers.arxiv_2608_21225.gameDominationNumber_sierpinskiGraph_rat_bounds`,
  `Papers.arxiv_2608_21225.gameDominationNumber_sierpinskiGraph_three_four_bounds`.
- **Total domination game bounds (Theorem 4.2, boundary witnesses, and scale comparisons)**:
  `Papers.arxiv_2608_21225.totalDominationNumber_sierpinskiGraph_one`,
  `Papers.arxiv_2608_21225.gameTotalDominationNumber_sierpinskiGraph_one`,
  `Papers.arxiv_2608_21225.gameTotalDominationNumber_sierpinskiGraph_le`,
  `Papers.arxiv_2608_21225.gameTotalDominationNumber_sierpinskiGraph_le_of_even`,
  `Papers.arxiv_2608_21225.gameTotalDominationNumber_sierpinskiGraph_le_of_odd`,
  `Papers.arxiv_2608_21225.totalDominationNumber_sierpinskiGraph_four_one_ne`,
  `Papers.arxiv_2608_21225.not_gameTotalDominationNumber_sierpinskiGraph_four_one_le`,
  `Papers.arxiv_2608_21225.totalDominationNumber_sierpinskiGraph_three_two_ne`,
  `Papers.arxiv_2608_21225.gameTotalDominationNumber_sierpinskiGraph_ge`,
  `Papers.arxiv_2608_21225.stallerGameTotalDominationNumber_sierpinskiGraph_ge`,
  `Papers.arxiv_2608_21225.gameTotalDominationNumber_sierpinskiGraph_bounds`,
  `Papers.arxiv_2608_21225.two_sub_two_div_mul_pow_le_gameTotalDominationNumber_sierpinskiGraph`,
  `one_add_half_mul_pow_sub_half_le_totalGrundyDominationNumber_sierpinskiGraph`.

## Source correspondence

Corresponds to `arXiv:2608.21225` (`main.tex`):
- Section 3: `\label{eq:1/2}`, `main.tex:362-369`,
  `main.tex:701-705`, and Theorem 3.3.
- Section 4: `\label{eq:total}`,
  `main.tex:735-741`, Theorem 4.2, and `main.tex:769-785`.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

In Section 4, the recalled total domination formula (`\label{eq:total}`, `main.tex:718-725`) and
deduced upper bound (`main.tex:735-741`) omit the hypothesis $n \ge 2$ needed when $p$ is even: for
$n = 1$ and $p \ge 2$, $S_p^1 \cong K_p$ has $\gamma_{\mathrm{t}}(S_p^1) =
\gamma_{\mathrm{tg}}(S_p^1) = 2$, so at $(p, n) = (4, 1)$ one has $\gamma_{\mathrm{t}}(S_4^1) = 2
\ne 4^{1-1}$ and $\gamma_{\mathrm{tg}}(S_4^1) = 2 \not\le 2 \cdot 4^{1-1} - 1$ (whereas for odd
$p \ge 3$ the bound $2p^{n-1} + 1$ holds for all $n \ge 1$). We formalize the parity bound under
`2 ≤ n`, the odd-$p$ bound for `1 ≤ n`, exact $n = 1$ values, and the $(p, n) = (4, 1)$ witnesses.
In `main.tex:769-775`, the prose quotes the even-$p$ expressions $\gamma_{\mathrm{t}}(S_p^n) =
p^{n-1}$ (refuted for odd $p$ at $(3, 2)$ by `totalDominationNumber_sierpinskiGraph_three_two_ne`)
and $\gamma_{\mathrm{tg}}(S_p^n) \le 2p^{n-1} - 1$, while $(2 - 2/p)p^{n-1} \le
\gamma_{\mathrm{tg}}(S_p^n)$ holds uniformly for $p \ge 3$, $n \ge 2$.
-/

public section

namespace SimpleGraph
noncomputable abbrev totalDominationNumber := @PaperLib.SimpleGraph.totalDominationNumber
end SimpleGraph

namespace Papers.arxiv_2608_21225

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Classical $2\gamma - 1$ Bound, Traceability, and $1/2$-Bounds -/

section ClassicalAndHalfBounds

/-- Combining $\gamma_{\mathrm{g}}(G) \le 2\gamma(G) - 1$ with the domination formula gives
$\gamma_{\mathrm{g}}(S_p^n) \le 2 \lfloor (p^n + p^{[\text{Even } n]}) / (p + 1) \rfloor - 1$. -/
theorem gameDominationNumber_sierpinskiGraph_le_two_mul_div_sub_one {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameDominationNumber ≤
      2 * ((p ^ n + p ^ (if Even n then 1 else 0)) / (p + 1)) - 1 := by
  have hne : Nonempty (Fin n → Fin p) := ⟨fun _ ↦ ⟨0, hp⟩⟩
  rw [← dominationNumber_sierpinskiGraph_top hp n]
  exact ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph
    n).gameDominationNumber_le_two_mul_dominationNumber_sub_one

/-- For $p \ge 2$ and $n \ge 1$, the Sierpiński graph $S_p^n$ is traceable. -/
theorem isTraceable_sierpinskiGraph {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).IsTraceable := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, hw⟩ := exists_isHamiltonian_walk_sierpinskiExtreme (p := p) (n := m + 1)
    (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (by simp)
  exact isTraceable_iff.mpr ⟨_, _, w, hw⟩

/-- For $p \ge 3$ and $n \ge 1$, $\gamma_{\mathrm{g}}(S_p^n) \le (p^n + 1) / 2$. -/
theorem gameDominationNumber_sierpinskiGraph_le_pow_add_one_div_two {p n : ℕ} (hp : 3 ≤ p)
    (hn : 1 ≤ n) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameDominationNumber ≤ (p ^ n + 1) / 2 := by
  have hne : Nonempty (Fin n → Fin p) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have h2g := ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph
    n).gameDominationNumber_le_two_mul_dominationNumber_sub_one
  have hpos := ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).one_le_dominationNumber_of_nonempty
  have hmul := mul_dominationNumber_sierpinskiGraph_top (by omega : 1 ≤ p) n
  have hrem_le : p ^ (if Even n then 1 else 0) ≤ p := by split_ifs <;> [simp; (simp; omega)]
  have hp_pow : p ≤ p ^ n := by simpa using Nat.pow_le_pow_right (by omega : 0 < p) hn
  have hsub_mul := Nat.mul_le_mul_left (p - 3) hp_pow
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  have h4mul :
      (k + 3 + 1) * (4 * ((⊤ : SimpleGraph (Fin (k + 3))).sierpinskiGraph n).dominationNumber) ≤
        (k + 3 + 1) * ((k + 3) ^ n + 3) := by
    have h4lhs :
        (k + 3 + 1) * (4 * ((⊤ : SimpleGraph (Fin (k + 3))).sierpinskiGraph n).dominationNumber) =
          4 * ((k + 3) ^ n + (k + 3) ^ (if Even n then 1 else 0)) := by rw [← hmul]; ring
    have hsplit : (k + 3 + 1) * ((k + 3) ^ n + 3) =
        4 * (k + 3) ^ n + k * (k + 3) ^ n + 3 * (k + 3) + 3 := by ring
    have h4p : 4 * (k + 3) ≤ k * (k + 3) + 3 * (k + 3) + 3 := by nlinarith
    simp only [Nat.add_sub_cancel] at hsub_mul; omega
  have h4 := Nat.le_of_mul_le_mul_left h4mul (by omega)
  exact h2g.trans ((Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by omega))

/-- Unconditional confirmation of the conclusions of `RallTraceableDominationGameConjecture` and
`HalfMinDegreeDominationGameConjecture` on $S_p^n$ ($p \ge 3$, $n \ge 1$). -/
theorem gameDominationNumber_sierpinskiGraph_le_half_card {p n : ℕ} (hp : 3 ≤ p) (hn : 1 ≤ n) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameDominationNumber ≤
      (Fintype.card (Fin n → Fin p) + 1) / 2 := by
  simpa [Fintype.card_fun, Fintype.card_fin] using
    gameDominationNumber_sierpinskiGraph_le_pow_add_one_div_two hp hn

end ClassicalAndHalfBounds

/-! ### 2. Main Domination Game Bounds and the $S_3^4$ Benchmark -/

section MainDominationGameBounds

private lemma inl_image_union_pendants_eq_univ_iff {p : ℕ} {A : Set (Fin 2 → Fin p)} :
    Sum.inl '' A ∪ sierpinskiGammaPendants p = Set.univ ↔ A = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun u ↦ ?_, fun h ↦ by subst h; ext (u | i) <;> simp⟩
  have hm : (Sum.inl u : (Fin 2 → Fin p) ⊕ Fin p) ∈
      Sum.inl '' A ∪ sierpinskiGammaPendants p := h ▸ trivial
  rcases hm with ⟨v, hv, hvu⟩ | hpen
  · exact Sum.inl.inj hvu ▸ hv
  · obtain ⟨_, ⟨⟩⟩ := mem_sierpinskiGammaPendants.mp hpen

private lemma inl_image_union_pendants_union_closedNeighborSet_inl {p : ℕ}
    (A : Set (Fin 2 → Fin p)) (v : Fin 2 → Fin p) :
    (Sum.inl '' A ∪ sierpinskiGammaPendants p) ∪
        (sierpinskiGamma p).closedNeighborSet (Sum.inl v) =
      Sum.inl '' (A ∪ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet v) ∪
        sierpinskiGammaPendants p := by
  ext (u | i) <;> simp [mem_closedNeighborSet]

private lemma not_closedNeighborSet_inl_subset_iff {p : ℕ} {A : Set (Fin 2 → Fin p)}
    {v : Fin 2 → Fin p} : ¬ (sierpinskiGamma p).closedNeighborSet (Sum.inl v) ⊆
      Sum.inl '' A ∪ sierpinskiGammaPendants p ↔
      ¬ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet v ⊆ A := by
  simp [Set.subset_def, mem_closedNeighborSet]

private lemma sierpinskiGraph_two_le_sierpinskiGamma_pair (p : ℕ) :
    ∀ (m : ℕ) (A : Set (Fin 2 → Fin p)), Aᶜ.ncard = m →
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).gameDominationNumberFrom A ≤
          (sierpinskiGamma p).gameDominationNumberFrom (Sum.inl '' A ∪ sierpinskiGammaPendants p) ∧
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).stallerGameDominationNumberFrom A ≤
          (sierpinskiGamma p).stallerGameDominationNumberFrom
            (Sum.inl '' A ∪ sierpinskiGammaPendants p) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A hmeas; by_cases hA : A = Set.univ
    · simp [hA]
    · have hB := mt inl_image_union_pendants_eq_univ_iff.mp hA
      have hncard_lt : ∀ {v : Fin 2 → Fin p},
          ¬ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet v ⊆ A →
          (A ∪ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet v)ᶜ.ncard < m :=
        fun hv ↦ by
          obtain ⟨u, huv, huA⟩ := Set.not_subset.mp hv; rw [← hmeas]
          exact Set.ncard_lt_ncard
            ⟨fun x hx hxA ↦ hx (Or.inl hxA), fun hsub ↦ hsub huA (Or.inr huv)⟩ (Set.toFinite _)
      refine ⟨?_, ?_⟩
      · obtain ⟨w, hw, heq⟩ := (sierpinskiGamma p).exists_move_gameDominationNumberFrom hB
        rcases w with v | i
        · have hv := not_closedNeighborSet_inl_subset_iff.mp hw
          have hstep :=
            ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).gameDominationNumberFrom_le_one_add hv
          have hih := (ih _ (hncard_lt hv) _ rfl).2
          rw [inl_image_union_pendants_union_closedNeighborSet_inl] at heq; omega
        · let eᵢ := sierpinskiExtreme p 2 i
          have hN_inr : ∀ {T : Set (Fin 2 → Fin p)}, eᵢ ∈ T →
              (sierpinskiGamma p).closedNeighborSet (Sum.inr i) ⊆
                Sum.inl '' T ∪ sierpinskiGammaPendants p := fun {T} heT z hz ↦ by
            rcases z with u | j
            · rcases (mem_closedNeighborSet _ _ _).mp hz with heq_z | hadj
              · cases heq_z
              · have hue : u = eᵢ := sierpinskiGamma_adj_inr_inl.mp hadj
                exact Or.inl ⟨u, hue ▸ heT, rfl⟩
            · exact Or.inr (mem_sierpinskiGammaPendants.mpr ⟨j, rfl⟩)
          have heᵢ_leg : ¬ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet eᵢ ⊆ A :=
            fun hs ↦ hw (hN_inr
              (hs (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).self_mem_closedNeighborSet eᵢ)))
          have hstep :=
            ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).gameDominationNumberFrom_le_one_add
              heᵢ_leg
          have hih := (ih _ (hncard_lt heᵢ_leg) _ rfl).2
          have hsub : (Sum.inl '' A ∪ sierpinskiGammaPendants p) ∪
              (sierpinskiGamma p).closedNeighborSet (Sum.inr i) ⊆
              Sum.inl '' (A ∪ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet eᵢ) ∪
                sierpinskiGammaPendants p :=
            Set.union_subset (Set.union_subset_union_left _ (Set.image_mono Set.subset_union_left))
              (hN_inr (Or.inr
                (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).self_mem_closedNeighborSet eᵢ)))
          have hanti := (sierpinskiGamma p).stallerGameDominationNumberFrom_anti hsub; omega
      · obtain ⟨v, hv, heq⟩ :=
          ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).exists_move_stallerGameDominationNumberFrom
            hA
        have hv' := not_closedNeighborSet_inl_subset_iff.mpr hv
        have hih := (ih _ (hncard_lt hv) _ rfl).1
        have hstep := (sierpinskiGamma p).one_add_gameDominationNumberFrom_le hv'
        rw [inl_image_union_pendants_union_closedNeighborSet_inl] at hstep; omega

/-- Pre-dominated comparison $\gamma_{\mathrm{g}}(S_p^2 \mid A) \le
\gamma_{\mathrm{g}}(\Gamma_p \mid A \cup X_p)$. -/
theorem gameDominationNumberFrom_sierpinskiGraph_two_le_sierpinskiGamma {p : ℕ}
    (A : Set (Fin 2 → Fin p)) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).gameDominationNumberFrom A ≤
      (sierpinskiGamma p).gameDominationNumberFrom (Sum.inl '' A ∪ sierpinskiGammaPendants p) :=
  (sierpinskiGraph_two_le_sierpinskiGamma_pair p Aᶜ.ncard A rfl).1

/-- Pre-dominated comparison $\gamma_{\mathrm{g}}'(S_p^2 \mid A) \le
\gamma_{\mathrm{g}}'(\Gamma_p \mid A \cup X_p)$. -/
theorem stallerGameDominationNumberFrom_sierpinskiGraph_two_le_sierpinskiGamma {p : ℕ}
    (A : Set (Fin 2 → Fin p)) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).stallerGameDominationNumberFrom A ≤
      (sierpinskiGamma p).stallerGameDominationNumberFrom
        (Sum.inl '' A ∪ sierpinskiGammaPendants p) :=
  (sierpinskiGraph_two_le_sierpinskiGamma_pair p Aᶜ.ncard A rfl).2

/-- Base-dimension upper bound ($n = 2$): for $p \ge 3$, $\gamma_{\mathrm{g}}(S_p^2) \le 2p - 2$. -/
theorem gameDominationNumber_sierpinskiGraph_two_le {p : ℕ} (hp : 3 ≤ p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).gameDominationNumber ≤ 2 * p - 2 := by
  rw [gameDominationNumber_def]
  have h := gameDominationNumberFrom_sierpinskiGraph_two_le_sierpinskiGamma (p := p) ∅
  rwa [Set.image_empty, Set.empty_union, gameDominationNumberFrom_sierpinskiGamma hp] at h

/-- Staller-start bound ($n = 2$, $p \ge 3$): $\gamma_{\mathrm{g}}'(S_p^2) \le 2p - 2$. -/
theorem stallerGameDominationNumber_sierpinskiGraph_two_le {p : ℕ} (hp : 3 ≤ p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).stallerGameDominationNumber ≤ 2 * p - 2 := by
  rw [stallerGameDominationNumber_def]
  have h := stallerGameDominationNumberFrom_sierpinskiGraph_two_le_sierpinskiGamma (p := p) ∅
  rwa [Set.image_empty, Set.empty_union, stallerGameDominationNumberFrom_sierpinskiGamma hp] at h

private lemma stallerPassStaller_sierpinskiCutComponent_le {p n : ℕ} (hp : 3 ≤ p)
    (s : Fin (n - 2) → Fin p) :
    (sierpinskiCutComponent p n s).stallerPassStallerGameDominationNumberFrom
        (sierpinskiCutComponentPendants p n s) ≤ 2 * p - 2 := by
  by_cases hs : s ∈ sierpinskiExtremeSet p (n - 2)
  · rw [(sierpinskiCutComponentIsoOfMem hs).stallerPassStallerGameDominationNumberFrom_eq,
      sierpinskiCutComponentIsoOfMem_image_pendants hs]
    exact stallerPassStallerGameDominationNumberFrom_sierpinskiGammaMinus_le hp
  · rw [(sierpinskiCutComponentIsoOfNotMem hs).stallerPassStallerGameDominationNumberFrom_eq,
      sierpinskiCutComponentIsoOfNotMem_image_pendants hs]
    exact stallerPassStallerGameDominationNumberFrom_sierpinskiGamma_le hp

private def sierpinskiTwoBlockBoundary (p : ℕ) {n : ℕ} (hn : 2 ≤ n) (s : Fin (n - 2) → Fin p) :
    Set (Fin n → Fin p) :=
  {u | u ∈ sierpinskiBlock p hn s ∧ sierpinskiSuffix hn u ∈ sierpinskiExtremeSet p 2}

private lemma sierpinskiTwoBlockBoundary_sep {p n : ℕ} (hn : 2 ≤ n) (s : Fin (n - 2) → Fin p)
    (w : Fin n → Fin p) (hw : w ∉ sierpinskiBlock p hn s) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).neighborSet w ∩ sierpinskiBlock p hn s ⊆
      sierpinskiTwoBlockBoundary p hn s := fun _ ⟨hadj, hu⟩ ↦
  ⟨hu, (sierpinskiSuffix_mem_sierpinskiExtremeSet_of_adj_of_ne
    (mt mem_sierpinskiBlock.mpr hw) (mem_sierpinskiBlock.mpr rfl) hu hadj).2⟩

private lemma sierpinskiBlockIso_image_twoBlockBoundary {p n : ℕ} (hn : 2 ≤ n)
    (s : Fin (n - 2) → Fin p) : sierpinskiBlockIso p hn s ''
      {u : sierpinskiBlock p hn s | u.1 ∈ sierpinskiTwoBlockBoundary p hn s} =
      sierpinskiExtremeSet p 2 := by
  ext t
  refine ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ (sierpinskiBlockIso_apply p hn s u).symm ▸ hu.2,
    fun ht ↦ ⟨(sierpinskiBlockIso p hn s).symm t,
      ⟨((sierpinskiBlockIso p hn s).symm t).2,
        by simpa [sierpinskiBlockIso_symm_coe, sierpinskiSuffix_sierpinskiJoin] using ht⟩,
      (sierpinskiBlockIso p hn s).apply_symm_apply t⟩⟩

private lemma twoBlock_ordinary_lower_pair {p n : ℕ} (hp : 3 ≤ p) (hn : 2 ≤ n) :
    (2 * p - 3) * p ^ (n - 2) ≤
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameDominationNumber ∧
      (2 * p - 3) * p ^ (n - 2) ≤
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).stallerGameDominationNumber := by
  classical
  have hsum : (2 * p - 3) * p ^ (n - 2) ≤ ∑ s : Fin (n - 2) → Fin p,
      (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).induce
        (sierpinskiBlock p hn s)).dominatorPassGameDominationNumberFrom
        {u : sierpinskiBlock p hn s | u.1 ∈ sierpinskiTwoBlockBoundary p hn s} := by
    rw [show (2 * p - 3) * p ^ (n - 2) = ∑ _s : Fin (n - 2) → Fin p, (2 * p - 3) by simp [mul_comm]]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [(sierpinskiBlockIso p hn s).dominatorPassGameDominationNumberFrom_eq,
      sierpinskiBlockIso_image_twoBlockBoundary hn s]
    exact dominatorPassGameDominationNumberFrom_sierpinskiExtremeSet hp
  exact ⟨hsum.trans (sum_dominatorPass_le_gameDominationNumber
      (pairwiseDisjoint_sierpinskiBlock p hn) (sierpinskiTwoBlockBoundary_sep hn)),
    hsum.trans (sum_dominatorPass_le_stallerGameDominationNumber
      (pairwiseDisjoint_sierpinskiBlock p hn) (sierpinskiTwoBlockBoundary_sep hn))⟩

private lemma cutGraph_upper_pair {p n : ℕ} (hp : 3 ≤ p) (hn3 : 3 ≤ n) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameDominationNumber ≤
        (2 * p - 2) * p ^ (n - 2) ∧
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).stallerGameDominationNumber ≤
        (2 * p - 2) * p ^ (n - 2) := by
  have hsum : ∑ s : Fin (n - 2) → Fin p,
      (sierpinskiCutComponent p n s).stallerPassStallerGameDominationNumberFrom
        (sierpinskiCutComponentPendants p n s) ≤ (2 * p - 2) * p ^ (n - 2) :=
    (Finset.sum_le_sum fun s _ ↦ stallerPassStaller_sierpinskiCutComponent_le hp s).trans_eq
      (by simp [mul_comm])
  refine ⟨(((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameDominationNumber_le_pendantCutEdgeSet
      (sierpinskiInterTwoBlockEdges p n)).trans ?_,
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).stallerGameDominationNumber_le_pendantCutEdgeSet
      (sierpinskiInterTwoBlockEdges p n)).trans ?_⟩
  · rw [← sierpinskiCutGraph_def, ← sierpinskiCutGraphPendants_def,
      (sierpinskiCutGraphIsoSigma hp hn3).gameDominationNumberFrom_eq,
      sierpinskiCutGraphIsoSigma_image_pendants hp hn3]
    exact (gameDominationNumberFrom_sigmaGraph_le _ _).trans hsum
  · rw [← sierpinskiCutGraph_def, ← sierpinskiCutGraphPendants_def,
      (sierpinskiCutGraphIsoSigma hp hn3).stallerGameDominationNumberFrom_eq,
      sierpinskiCutGraphIsoSigma_image_pendants hp hn3]
    exact (stallerGameDominationNumberFrom_sigmaGraph_le _ _).trans hsum

/-- Lower bound ($p \ge 3$, $n \ge 2$): $(2p - 3) p^{n-2} \le \gamma_{\mathrm{g}}(S_p^n)$. -/
theorem gameDominationNumber_sierpinskiGraph_ge {p n : ℕ} (hp : 3 ≤ p) (hn : 2 ≤ n) :
    (2 * p - 3) * p ^ (n - 2) ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameDominationNumber :=
  (twoBlock_ordinary_lower_pair hp hn).1

/-- Lower bound ($p \ge 3$, $n \ge 2$): $(2p - 3) p^{n-2} \le \gamma_{\mathrm{g}}'(S_p^n)$. -/
theorem stallerGameDominationNumber_sierpinskiGraph_ge {p n : ℕ} (hp : 3 ≤ p) (hn : 2 ≤ n) :
    (2 * p - 3) * p ^ (n - 2) ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).stallerGameDominationNumber :=
  (twoBlock_ordinary_lower_pair hp hn).2

/-- Upper bound ($p \ge 3$, $n \ge 2$): $\gamma_{\mathrm{g}}(S_p^n) \le (2p - 2) p^{n-2}$. -/
theorem gameDominationNumber_sierpinskiGraph_le {p n : ℕ} (hp : 3 ≤ p) (hn : 2 ≤ n) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameDominationNumber ≤
      (2 * p - 2) * p ^ (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simpa using gameDominationNumber_sierpinskiGraph_two_le hp
  · exact (cutGraph_upper_pair hp hn3).1

/-- Upper bound ($p \ge 3$, $n \ge 2$): $\gamma_{\mathrm{g}}'(S_p^n) \le (2p - 2) p^{n-2}$. -/
theorem stallerGameDominationNumber_sierpinskiGraph_le {p n : ℕ} (hp : 3 ≤ p) (hn : 2 ≤ n) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).stallerGameDominationNumber ≤
      (2 * p - 2) * p ^ (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simpa using stallerGameDominationNumber_sierpinskiGraph_two_le hp
  · exact (cutGraph_upper_pair hp hn3).2

/-- Combined bounds for $\gamma_{\mathrm{g}}(S_p^n)$ and $\gamma_{\mathrm{g}}'(S_p^n)$ ($p \ge 3$,
$n \ge 2$). -/
theorem gameDominationNumber_sierpinskiGraph_bounds {p n : ℕ} (hp : 3 ≤ p) (hn : 2 ≤ n) :
    (2 * p - 3) * p ^ (n - 2) ≤
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameDominationNumber ∧
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameDominationNumber ≤
        (2 * p - 2) * p ^ (n - 2) ∧
      (2 * p - 3) * p ^ (n - 2) ≤
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).stallerGameDominationNumber ∧
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).stallerGameDominationNumber ≤
        (2 * p - 2) * p ^ (n - 2) :=
  ⟨gameDominationNumber_sierpinskiGraph_ge hp hn, gameDominationNumber_sierpinskiGraph_le hp hn,
   stallerGameDominationNumber_sierpinskiGraph_ge hp hn,
   stallerGameDominationNumber_sierpinskiGraph_le hp hn⟩

/-- Rational order-fraction bounds on $S_p^n$ ($p \ge 3$, $n \ge 2$) between
$\frac{2p - 3}{p^2} |V(S_p^n)|$ and $\frac{2(p - 1)}{p^2} |V(S_p^n)|$. -/
theorem gameDominationNumber_sierpinskiGraph_rat_bounds {p n : ℕ} (hp : 3 ≤ p) (hn : 2 ≤ n) :
    ((2 * (p : ℚ) - 3) / (p : ℚ) ^ 2) * (Fintype.card (Fin n → Fin p) : ℚ) ≤
        (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameDominationNumber : ℚ) ∧
      (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameDominationNumber : ℚ) ≤
        (2 * ((p : ℚ) - 1) / (p : ℚ) ^ 2) * (Fintype.card (Fin n → Fin p) : ℚ) ∧
      ((2 * (p : ℚ) - 3) / (p : ℚ) ^ 2) * (Fintype.card (Fin n → Fin p) : ℚ) ≤
        (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).stallerGameDominationNumber : ℚ) ∧
      (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).stallerGameDominationNumber : ℚ) ≤
        (2 * ((p : ℚ) - 1) / (p : ℚ) ^ 2) * (Fintype.card (Fin n → Fin p) : ℚ) := by
  have hp2 : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  have hcard : (Fintype.card (Fin n → Fin p) : ℚ) = (p : ℚ) ^ (n - 2) * (p : ℚ) ^ 2 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    conv_lhs => rw [show n = n - 2 + 2 by omega, pow_add]
  have hdiv : ∀ c : ℕ, (c : ℚ) / (p : ℚ) ^ 2 * (Fintype.card (Fin n → Fin p) : ℚ) =
      ((c * p ^ (n - 2) : ℕ) : ℚ) := fun c ↦ by
    rw [hcard, Nat.cast_mul, Nat.cast_pow, div_mul_eq_mul_div, mul_div_assoc,
      mul_div_cancel_right₀ _ hp2]
  have h1c : (2 * (p : ℚ) - 3) = ((2 * p - 3 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * p), Nat.cast_mul]; norm_num
  have h2c : 2 * ((p : ℚ) - 1) = ((2 * p - 2 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * p), Nat.cast_mul]; ring
  rw [h1c, h2c, hdiv (2 * p - 3), hdiv (2 * p - 2)]
  obtain ⟨h1, h2, h3, h4⟩ := gameDominationNumber_sierpinskiGraph_bounds hp hn
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩

/-- Concrete bounds on $S_3^4$: $27 \le \gamma_{\mathrm{g}}(S_3^4), \gamma_{\mathrm{g}}'(S_3^4) \le
36$. -/
theorem gameDominationNumber_sierpinskiGraph_three_four_bounds :
    27 ≤ ((⊤ : SimpleGraph (Fin 3)).sierpinskiGraph 4).gameDominationNumber ∧
      ((⊤ : SimpleGraph (Fin 3)).sierpinskiGraph 4).gameDominationNumber ≤ 36 ∧
      27 ≤ ((⊤ : SimpleGraph (Fin 3)).sierpinskiGraph 4).stallerGameDominationNumber ∧
      ((⊤ : SimpleGraph (Fin 3)).sierpinskiGraph 4).stallerGameDominationNumber ≤ 36 := by
  simpa using gameDominationNumber_sierpinskiGraph_bounds (p := 3) (n := 4) (by decide) (by decide)

end MainDominationGameBounds

/-! ### 3. Total Domination Game Bounds, Boundary Witnesses, and Scale Inequalities -/

section TotalDominationGameBounds

/-- For $p \ge 2$, $\gamma_{\mathrm{t}}(S_p^1) = 2$ since $S_p^1 \cong K_p$. -/
theorem totalDominationNumber_sierpinskiGraph_one {p : ℕ} (hp : 2 ≤ p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 1).totalDominationNumber = 2 := by
  have hnt : Nontrivial (Fin p) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  dsimp only [SimpleGraph.totalDominationNumber]
  rw [sierpinskiGraph_top_one_eq_top p, totalDominationNumber_top]

/-- For $p \ge 2$, $\gamma_{\mathrm{tg}}(S_p^1) = 2$ since $S_p^1 \cong K_p$. -/
theorem gameTotalDominationNumber_sierpinskiGraph_one {p : ℕ} (hp : 2 ≤ p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 1).gameTotalDominationNumber = 2 := by
  have hnt : Nontrivial (Fin p) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  rw [(sierpinskiGraphOneIsoFinTop p).gameTotalDominationNumber_eq, gameTotalDominationNumber_top]

/-- Upper bound for $\gamma_{\mathrm{tg}}(S_p^n)$ ($p \ge 2$, $n \ge 2$): $2p^{n-1} - 1$ for even
$p$ and $2p^{n-1} + 1$ for odd $p$. -/
theorem gameTotalDominationNumber_sierpinskiGraph_le {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameTotalDominationNumber ≤
      if Even p then 2 * p ^ (n - 1) - 1 else 2 * p ^ (n - 1) + 1 := by
  have hne : Nonempty (Fin n → Fin p) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hiso : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).HasNoIsolatedVertices :=
    hasNoIsolatedVertices_iff.mpr fun v ↦
      neighborSet_sierpinskiGraph_top_nonempty hp (by omega : 1 ≤ n) v
  have hpow1 : 1 ≤ p ^ (n - 1) := Nat.one_le_pow (n - 1) p (by omega)
  have h2gt := ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph
    n).gameTotalDominationNumber_le_two_mul_totalDominationNumber_sub_one hiso
  rw [totalDominationNumber_sierpinskiGraph_top hp hn] at h2gt; split_ifs at h2gt ⊢ <;> omega

/-- Even-base upper bound ($p \ge 2$, $n \ge 2$): $\gamma_{\mathrm{tg}}(S_p^n) \le 2p^{n-1} - 1$. -/
theorem gameTotalDominationNumber_sierpinskiGraph_le_of_even {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n)
    (hev : Even p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameTotalDominationNumber ≤
      2 * p ^ (n - 1) - 1 := by
  simpa [hev] using gameTotalDominationNumber_sierpinskiGraph_le hp hn

/-- Odd-base upper bound ($p \ge 3$, $n \ge 1$): $\gamma_{\mathrm{tg}}(S_p^n) \le 2p^{n-1} + 1$. -/
theorem gameTotalDominationNumber_sierpinskiGraph_le_of_odd {p n : ℕ} (hp : 3 ≤ p) (hn : 1 ≤ n)
    (hodd : Odd p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameTotalDominationNumber ≤
      2 * p ^ (n - 1) + 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [gameTotalDominationNumber_sierpinskiGraph_one (by omega)]; simp
  · simpa [Nat.not_even_iff_odd.mpr hodd] using
      gameTotalDominationNumber_sierpinskiGraph_le (p := p) (by omega) hn2

/-- Boundary witness at $(p, n) = (4, 1)$: $\gamma_{\mathrm{t}}(S_4^1) = 2 \ne 4^{1-1}$. -/
theorem totalDominationNumber_sierpinskiGraph_four_one_ne :
    ((⊤ : SimpleGraph (Fin 4)).sierpinskiGraph 1).totalDominationNumber = 2 ∧
      ((⊤ : SimpleGraph (Fin 4)).sierpinskiGraph 1).totalDominationNumber ≠ 4 ^ (1 - 1) := by
  have h := totalDominationNumber_sierpinskiGraph_one (p := 4) (by decide); exact ⟨h, by omega⟩

/-- Boundary witness: $\gamma_{\mathrm{tg}}(S_4^1) = 2 \not\le 2 \cdot 4^{1-1} - 1$. -/
theorem not_gameTotalDominationNumber_sierpinskiGraph_four_one_le :
    ((⊤ : SimpleGraph (Fin 4)).sierpinskiGraph 1).gameTotalDominationNumber = 2 ∧
      ¬ ((⊤ : SimpleGraph (Fin 4)).sierpinskiGraph 1).gameTotalDominationNumber ≤
        2 * 4 ^ (1 - 1) - 1 := by
  have h := gameTotalDominationNumber_sierpinskiGraph_one (p := 4) (by decide); exact ⟨h, by omega⟩

/-- Odd-base witness at $(p, n) = (3, 2)$: $\gamma_{\mathrm{t}}(S_3^2) \ne 3^{2-1}$. -/
theorem totalDominationNumber_sierpinskiGraph_three_two_ne :
    ((⊤ : SimpleGraph (Fin 3)).sierpinskiGraph 2).totalDominationNumber ≠ 3 ^ (2 - 1) := by
  dsimp only [SimpleGraph.totalDominationNumber]
  rw [totalDominationNumber_sierpinskiGraph_top_of_odd (by decide) (by decide) (by decide)]
  decide

private lemma twoBlock_total_lower_pair {p n : ℕ} (hp : 3 ≤ p) (hn : 2 ≤ n) :
    (2 * p - 2) * p ^ (n - 2) ≤
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameTotalDominationNumber ∧
      (2 * p - 2) * p ^ (n - 2) ≤
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).stallerGameTotalDominationNumber := by
  classical
  have hsum : (2 * p - 2) * p ^ (n - 2) ≤ ∑ s : Fin (n - 2) → Fin p,
      (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).induce
        (sierpinskiBlock p hn s)).dominatorPassGameTotalDominationNumberFrom
          {u : sierpinskiBlock p hn s | u.1 ∈ sierpinskiTwoBlockBoundary p hn s} := by
    rw [show (2 * p - 2) * p ^ (n - 2) = ∑ _s : Fin (n - 2) → Fin p, (2 * p - 2) by simp [mul_comm]]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [(sierpinskiBlockIso p hn s).dominatorPassGameTotalDominationNumberFrom_eq,
      sierpinskiBlockIso_image_twoBlockBoundary hn s]
    exact dominatorPassGameTotalDominationNumberFrom_sierpinskiExtremeSet hp
  exact ⟨hsum.trans (sum_dominatorPassTotal_le_gameTotalDominationNumber
      (pairwiseDisjoint_sierpinskiBlock p hn) (sierpinskiTwoBlockBoundary_sep hn)),
    hsum.trans (sum_dominatorPassTotal_le_stallerGameTotalDominationNumber
      (pairwiseDisjoint_sierpinskiBlock p hn) (sierpinskiTwoBlockBoundary_sep hn))⟩

/-- Lower bound ($p \ge 3$, $n \ge 2$): $(2p - 2) p^{n-2} \le \gamma_{\mathrm{tg}}(S_p^n)$. -/
theorem gameTotalDominationNumber_sierpinskiGraph_ge {p n : ℕ} (hp : 3 ≤ p) (hn : 2 ≤ n) :
    (2 * p - 2) * p ^ (n - 2) ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameTotalDominationNumber :=
  (twoBlock_total_lower_pair hp hn).1

/-- Lower bound ($p \ge 3$, $n \ge 2$): $(2p - 2) p^{n-2} \le \gamma_{\mathrm{tg}}'(S_p^n)$. -/
theorem stallerGameTotalDominationNumber_sierpinskiGraph_ge {p n : ℕ} (hp : 3 ≤ p) (hn : 2 ≤ n) :
    (2 * p - 2) * p ^ (n - 2) ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).stallerGameTotalDominationNumber :=
  (twoBlock_total_lower_pair hp hn).2

/-- Combined lower bounds for $\gamma_{\mathrm{tg}}(S_p^n)$ and $\gamma_{\mathrm{tg}}'(S_p^n)$
($p \ge 3$, $n \ge 2$). -/
theorem gameTotalDominationNumber_sierpinskiGraph_bounds {p n : ℕ} (hp : 3 ≤ p) (hn : 2 ≤ n) :
    (2 * p - 2) * p ^ (n - 2) ≤
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameTotalDominationNumber ∧
      (2 * p - 2) * p ^ (n - 2) ≤
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).stallerGameTotalDominationNumber :=
  twoBlock_total_lower_pair hp hn

/-- Rational scale form ($p \ge 3$, $n \ge 2$): $(2 - 2/p) p^{n-1} \le
\gamma_{\mathrm{tg}}(S_p^n)$. -/
theorem two_sub_two_div_mul_pow_le_gameTotalDominationNumber_sierpinskiGraph {p n : ℕ}
    (hp : 3 ≤ p) (hn : 2 ≤ n) : ((2 : ℚ) - 2 / p) * (p : ℚ) ^ (n - 1) ≤
      (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).gameTotalDominationNumber : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (p : ℚ) ^ (n - 1) = (p : ℚ) * (p : ℚ) ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hlhs : ((2 : ℚ) - 2 / p) * (p : ℚ) ^ (n - 1) =
      (((2 * p - 2) * p ^ (n - 2) : ℕ) : ℚ) := by
    rw [hpow, ← mul_assoc, sub_mul, div_mul_cancel₀ _ hp0, Nat.cast_mul,
      Nat.cast_sub (by omega : 2 ≤ 2 * p), Nat.cast_mul, Nat.cast_pow]; ring
  rw [hlhs]; exact_mod_cast gameTotalDominationNumber_sierpinskiGraph_ge hp hn

/-- Rational scale form of Kos's total Grundy lower bound ($p \ge 2$, $n \ge 1$):
$(1 + p/2) p^{n-1} - p/2 \le \gamma_{\mathrm{gr}}^{\mathrm{t}}(S_p^n)$. -/
theorem one_add_half_mul_pow_sub_half_le_totalGrundyDominationNumber_sierpinskiGraph {p n : ℕ}
    (hp : 2 ≤ p) (hn : 1 ≤ n) : (1 + (p : ℚ) / 2) * (p : ℚ) ^ (n - 1) - (p : ℚ) / 2 ≤
      (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).totalGrundyDominationNumber : ℚ) := by
  have hge := totalGrundyDominationNumber_sierpinskiGraph_top_ge hp hn
  have hdvd : 2 ∣ p * (p ^ (n - 1) - 1) := by
    rcases Nat.even_or_odd p with ⟨k, rfl⟩ | hp_odd
    · exact ⟨k * ((k + k) ^ (n - 1) - 1), by ring⟩
    · obtain ⟨k, hk⟩ := hp_odd.pow (n := n - 1)
      exact ⟨p * k, by rw [show p ^ (n - 1) - 1 = 2 * k by omega]; ring⟩
  obtain ⟨m, hm⟩ := hdvd; rw [hm, Nat.mul_div_right _ (by omega : 0 < 2)] at hge
  have h2ge : 2 * p ^ (n - 1) + p * (p ^ (n - 1) - 1) ≤
      2 * ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).totalGrundyDominationNumber := by omega
  have h2q : ((2 * p ^ (n - 1) + p * (p ^ (n - 1) - 1) : ℕ) : ℚ) ≤
      ((2 * ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph
        n).totalGrundyDominationNumber : ℕ) : ℚ) := by
    exact_mod_cast h2ge
  have hpow1 : 1 ≤ p ^ (n - 1) := Nat.one_le_pow (n - 1) p (by omega)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hpow1, Nat.cast_ofNat,
    Nat.cast_one] at h2q; linarith

end TotalDominationGameBounds

end Papers.arxiv_2608_21225
