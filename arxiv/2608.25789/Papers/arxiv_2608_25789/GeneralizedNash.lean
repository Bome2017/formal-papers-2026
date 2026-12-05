module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cotrina, Raúl Fierro, Rubén López,
   "Sequential Stability of the Value Function and the Solution Mapping in Berge's Maximum
   Theorem via Variational Convergence", arXiv:2608.25789, https://arxiv.org/abs/2608.25789.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_25789/README.md.
-/

public import Papers.arxiv_2608_25789.MainStability
public import PaperLib.Optimization.GameTheory.Basic

/-!
# Stability of Generalized Nash Equilibrium Problems (GNEP)

Sequential stability of generalized Nash equilibrium problems (GNEPs) and Nash equilibrium
problems (NEPs) with finitely many players (`ι : Type*`, `[Finite ι]`, strategy spaces `X ν` with
`[MetricSpace (X ν)]` and `[ProperSpace (X ν)]` — instantiable in particular on heterogeneous
Euclidean spaces `EuclideanSpace ℝ (Fin (n ν))`), with equivalence bridges between `nepSet` and
`GameTheory.IsNashEquilibriumOn`.

## Main declarations

- `Papers.arxiv_2608_25789.otherPlayers`: projection dropping player `ν` from `Π μ, X μ`.
- `Papers.arxiv_2608_25789.insertPlayer`: reassembly `(x_ν, x_{-ν}) ↦ x`.
- `Papers.arxiv_2608_25789.splitPlayerHomeomorph`: homeomorphism `(Π μ, X μ) ≃ₜ X ν × X_{-ν}`.
- `Papers.arxiv_2608_25789.gnepBestResponse` / `Papers.arxiv_2608_25789.gnepValue`:
  best-response multifunction $S_\nu$ and marginal value function $v_\nu$ of player $\nu$.
- `Papers.arxiv_2608_25789.gnepSet` / `Papers.arxiv_2608_25789.nepSet`: sets of generalized
  Nash equilibria and Nash equilibria, plus bridges `mem_nepSet_iff_isNashEquilibriumOn` and
  `mem_nepSet_coe_iff_isNashEquilibriumOn` to `GameTheory.IsNashEquilibriumOn`.
- `Papers.arxiv_2608_25789.mem_K_of_mem_gnepSet`: ambient-box membership $x \in \prod_\nu K_\nu$
  of generalized Nash equilibria whenever $X_\nu(\cdot) \subseteq K_\nu$.
- `Papers.arxiv_2608_25789.gnepSet_eq_iInter_graph`: graph-intersection formula
  $\mathrm{GNEP}(\{\theta_\nu, X_\nu\}_\nu) = \bigcap_\nu \mathrm{gph}\, S_\nu$.
- `Papers.arxiv_2608_25789.theorem_GNEP1_a` / `Papers.arxiv_2608_25789.theorem_GNEP1_b`:
  outer sequential stability of generalized Nash equilibria and continuous convergence of marginal
  player value functions under continuous convergence of payoffs and feasible multifunctions.
- `Papers.arxiv_2608_25789.cor_nep`: outer sequential stability of Nash equilibria when strategy
  sets converge in the Painlevé–Kuratowski sense (with `cor_nep_isNashEquilibriumOn` stated on
  `GameTheory.IsNashEquilibriumOn`).
- `Papers.arxiv_2608_25789.gnep_witness_two_players` /
  `Papers.arxiv_2608_25789.gnep_witness_euclidean`: nontrivial coupled-constraint GNEP witnesses
  on $\mathbb{R}$ and on heterogeneous proper Euclidean spaces `EuclideanSpace ℝ (Fin (n ν))`.

## Source correspondence

- `ArXiv.tex`, Section 4.1 (lines 1110–1201):
  - Equations `(7)`–`(8)` (`\label{NEP}`, lines 1123–1149): `otherPlayers`,
    `insertPlayer`, `playerObj`, `gnepBestResponse`, `gnepValue`, `gnepSet`,
    `mem_K_of_mem_gnepSet`, `nepSet`, `mem_nepSet_iff_isNashEquilibriumOn`,
    `mem_nepSet_coe_iff_isNashEquilibriumOn`.
  - Equation `(9)` (`\label{eq:formula-gnep}`, line 1152): `gnepSet_eq_iInter_graph`.
  - Theorem 4.1 (`\label{GNEP1}`, lines 1156–1174): `theorem_GNEP1_a`, `theorem_GNEP1_b`.
  - Corollary 4.1 (`\label{cor:nep}`, lines 1178–1183): `cor_nep`,
    `cor_nep_isNashEquilibriumOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_25789

open Filter Set Topology
open scoped Topology

section GNEPSetup

variable {ι : Type*} {X : ι → Type*}

/-- The strategy profile $x_{-\nu}$ of all players other than `ν`. -/
def otherPlayers (ν : ι) (x : Π μ, X μ) : Π μ : {μ : ι // μ ≠ ν}, X μ.1 :=
  fun μ ↦ x μ.1

lemma otherPlayers_def (ν : ι) (x : Π μ, X μ) :
    otherPlayers ν x = fun μ : {μ : ι // μ ≠ ν} ↦ x μ.1 := rfl

@[simp, grind =]
lemma otherPlayers_apply (ν : ι) (x : Π μ, X μ) (μ : {μ : ι // μ ≠ ν}) :
    otherPlayers ν x μ = x μ.1 := rfl

/-- Continuity of the projection dropping player `ν`'s strategy coordinate. -/
theorem continuous_otherPlayers [∀ μ, TopologicalSpace (X μ)] (ν : ι) :
    Continuous (otherPlayers (X := X) ν) :=
  continuous_pi fun μ ↦ continuous_apply μ.1

/-- Combine player `ν`'s strategy `a : X ν` with the rival players' profile `z`. -/
noncomputable def insertPlayer (ν : ι) (a : X ν) (z : Π μ : {μ : ι // μ ≠ ν}, X μ.1) :
    Π μ, X μ := by
  classical
  exact fun μ ↦ if h : μ = ν then h ▸ a else z ⟨μ, h⟩

@[simp, grind =]
lemma insertPlayer_self (ν : ι) (a : X ν) (z : Π μ : {μ : ι // μ ≠ ν}, X μ.1) :
    insertPlayer ν a z ν = a := by
  classical
  simp [insertPlayer]

@[simp, grind =]
lemma insertPlayer_of_ne (ν : ι) (a : X ν) (z : Π μ : {μ : ι // μ ≠ ν}, X μ.1)
    {μ : ι} (h : μ ≠ ν) :
    insertPlayer ν a z μ = z ⟨μ, h⟩ := by
  classical
  simp [insertPlayer, h]

@[simp, grind =]
lemma otherPlayers_insertPlayer (ν : ι) (a : X ν)
    (z : Π μ : {μ : ι // μ ≠ ν}, X μ.1) :
    otherPlayers ν (insertPlayer ν a z) = z := by
  ext ⟨μ, hμ⟩
  simp [hμ]

@[simp, grind =]
lemma insertPlayer_otherPlayers (ν : ι) (x : Π μ, X μ) :
    insertPlayer ν (x ν) (otherPlayers ν x) = x := by
  classical
  ext μ
  by_cases h : μ = ν
  · subst h; simp
  · simp [h]

/-- Homeomorphism splitting a strategy profile `x` into `(x_ν, x_{-ν})`. -/
noncomputable def splitPlayerHomeomorph [∀ μ, TopologicalSpace (X μ)] (ν : ι) :
    (Π μ, X μ) ≃ₜ X ν × Π μ : {μ : ι // μ ≠ ν}, X μ.1 where
  toFun x := (x ν, otherPlayers ν x)
  invFun p := insertPlayer ν p.1 p.2
  left_inv x := insertPlayer_otherPlayers ν x
  right_inv p := Prod.ext (insertPlayer_self ν p.1 p.2) (otherPlayers_insertPlayer ν p.1 p.2)
  continuous_toFun := (continuous_apply ν).prodMk (continuous_otherPlayers ν)
  continuous_invFun := by
    classical
    refine continuous_pi fun μ ↦ ?_
    by_cases h : μ = ν
    · subst h
      have heq : (fun p : X μ × Π μ' : {μ' : ι // μ' ≠ μ}, X μ'.1 ↦
          insertPlayer μ p.1 p.2 μ) = Prod.fst := funext fun p ↦ insertPlayer_self μ p.1 p.2
      rw [heq]
      exact continuous_fst
    · have heq : (fun p : X ν × Π μ' : {μ' : ι // μ' ≠ ν}, X μ'.1 ↦
          insertPlayer ν p.1 p.2 μ) = fun p ↦ p.2 (⟨μ, h⟩ : {μ' : ι // μ' ≠ ν}) :=
        funext fun p ↦ insertPlayer_of_ne ν p.1 p.2 h
      rw [heq]
      exact (continuous_apply (⟨μ, h⟩ : {μ' : ι // μ' ≠ ν})).comp continuous_snd

@[simp, grind =]
lemma splitPlayerHomeomorph_apply [∀ μ, TopologicalSpace (X μ)] (ν : ι) (x : Π μ, X μ) :
    splitPlayerHomeomorph ν x = (x ν, otherPlayers ν x) := rfl

@[simp, grind =]
lemma splitPlayerHomeomorph_symm_apply [∀ μ, TopologicalSpace (X μ)] (ν : ι)
    (p : X ν × Π μ : {μ : ι // μ ≠ ν}, X μ.1) :
    (splitPlayerHomeomorph ν).symm p = insertPlayer ν p.1 p.2 := rfl

/-- Continuity of the profile reassembly map `(a, z) ↦ insertPlayer ν a z`. -/
theorem continuous_insertPlayer [∀ μ, TopologicalSpace (X μ)] (ν : ι) :
    Continuous (fun p : X ν × Π μ : {μ : ι // μ ≠ ν}, X μ.1 ↦ insertPlayer ν p.1 p.2) :=
  (splitPlayerHomeomorph (X := X) ν).symm.continuous

/-- A sequence of strategy profiles converges to `x` if and only if player `ν`'s coordinates and
the rival players' profiles both converge. -/
theorem tendsto_insertPlayer_iff [∀ μ, TopologicalSpace (X μ)] {ν : ι}
    {xk : ℕ → Π μ, X μ} {x : Π μ, X μ} :
    Tendsto xk atTop (𝓝 x) ↔
      Tendsto (fun k ↦ xk k ν) atTop (𝓝 (x ν)) ∧
      Tendsto (fun k ↦ otherPlayers ν (xk k)) atTop (𝓝 (otherPlayers ν x)) := by
  refine ⟨fun h ↦ ⟨(continuous_apply ν).continuousAt.tendsto.comp h,
      (continuous_otherPlayers ν).continuousAt.tendsto.comp h⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have heq : xk = fun k ↦ insertPlayer ν (xk k ν) (otherPlayers ν (xk k)) :=
    funext fun k ↦ (insertPlayer_otherPlayers ν (xk k)).symm
  have heq_x : x = insertPlayer ν (x ν) (otherPlayers ν x) :=
    (insertPlayer_otherPlayers ν x).symm
  rw [heq, heq_x]
  exact (continuous_insertPlayer ν).continuousAt.tendsto.comp (h1.prodMk_nhds h2)

/-- The payoff of player `ν` expressed as a function of `(a, z) = (x_ν, x_{-ν})`. -/
noncomputable def playerObj (ν : ι) (θ : Π _ : ι, (Π μ, X μ) → EReal)
    (a : X ν) (z : Π μ : {μ : ι // μ ≠ ν}, X μ.1) : EReal :=
  θ ν (insertPlayer ν a z)

lemma playerObj_def (ν : ι) (θ : Π _ : ι, (Π μ, X μ) → EReal) (a : X ν)
    (z : Π μ : {μ : ι // μ ≠ ν}, X μ.1) :
    playerObj ν θ a z = θ ν (insertPlayer ν a z) := rfl

@[simp, grind =]
lemma playerObj_apply (ν : ι) (θ : Π _ : ι, (Π μ, X μ) → EReal) (a : X ν)
    (z : Π μ : {μ : ι // μ ≠ ν}, X μ.1) :
    playerObj ν θ a z = θ ν (insertPlayer ν a z) := rfl

/-- Best-response multifunction
$S_\nu(x_{-\nu}) = \arg\max_{x_\nu \in X_\nu(x_{-\nu})} \theta_\nu(x_\nu, x_{-\nu})$ for player
`ν`. -/
noncomputable def gnepBestResponse (ν : ι) (θ : (Π μ, X μ) → EReal)
    (Xmap : (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν))
    (z : Π μ : {μ : ι // μ ≠ ν}, X μ.1) : Set (X ν) :=
  solMap (fun a z' ↦ θ (insertPlayer ν a z')) Xmap z

lemma gnepBestResponse_def (ν : ι) (θ : (Π μ, X μ) → EReal)
    (Xmap : (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν))
    (z : Π μ : {μ : ι // μ ≠ ν}, X μ.1) :
    gnepBestResponse ν θ Xmap z = solMap (fun a z' ↦ θ (insertPlayer ν a z')) Xmap z := rfl

/-- Marginal value function
$v_\nu(x_{-\nu}) = \sup_{x_\nu \in X_\nu(x_{-\nu})} \theta_\nu(x_\nu, x_{-\nu})$ for player `ν`. -/
noncomputable def gnepValue (ν : ι) (θ : (Π μ, X μ) → EReal)
    (Xmap : (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν))
    (z : Π μ : {μ : ι // μ ≠ ν}, X μ.1) : EReal :=
  valueFn (fun a z' ↦ θ (insertPlayer ν a z')) Xmap z

lemma gnepValue_def (ν : ι) (θ : (Π μ, X μ) → EReal)
    (Xmap : (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν))
    (z : Π μ : {μ : ι // μ ≠ ν}, X μ.1) :
    gnepValue ν θ Xmap z = valueFn (fun a z' ↦ θ (insertPlayer ν a z')) Xmap z := rfl

/-- The set of generalized Nash equilibria $\mathrm{GNEP}(\{\theta_\nu, X_\nu\}_\nu)$: strategy
profiles $x = (x_\nu)_\nu$ such that $x_\nu \in S_\nu(x_{-\nu})$ for every player `ν`. -/
def gnepSet (θ : Π _ : ι, (Π μ, X μ) → EReal)
    (Xmap : Π ν, (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν)) :
    Set (Π μ, X μ) :=
  {x | ∀ ν, x ν ∈ gnepBestResponse ν (θ ν) (Xmap ν) (otherPlayers ν x)}

lemma gnepSet_def (θ : Π _ : ι, (Π μ, X μ) → EReal)
    (Xmap : Π ν, (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν)) :
    gnepSet θ Xmap =
      {x | ∀ ν, x ν ∈ gnepBestResponse ν (θ ν) (Xmap ν) (otherPlayers ν x)} :=
  rfl

@[simp, grind =]
lemma mem_gnepSet_iff {θ : Π _ : ι, (Π μ, X μ) → EReal}
    {Xmap : Π ν, (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν)}
    {x : Π μ, X μ} :
    x ∈ gnepSet θ Xmap ↔
      ∀ ν, x ν ∈ gnepBestResponse ν (θ ν) (Xmap ν) (otherPlayers ν x) :=
  Iff.rfl

/-- Whenever every player's feasible multifunction takes values inside `K ν`, every generalized
Nash equilibrium lies in the ambient strategy box $\prod_\nu K_\nu$. -/
theorem mem_K_of_mem_gnepSet {K : Π ν, Set (X ν)}
    {θ : Π _ : ι, (Π μ, X μ) → EReal}
    {Xmap : Π ν, (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν)}
    {x : Π μ, X μ}
    (hsub : ∀ ν z, Xmap ν z ⊆ K ν) (hx : x ∈ gnepSet θ Xmap) :
    ∀ ν, x ν ∈ K ν :=
  fun ν ↦ hsub ν (otherPlayers ν x) (hx ν).1

/-- Equivalence of `gnepSet θ Xmap` with the ambient-box formulation in $\prod_\nu K_\nu$ whenever
$X_\nu(x_{-\nu}) \subseteq K_\nu$ for all `ν` and $x_{-\nu}$. -/
theorem gnepSet_eq_sep_K {K : Π ν, Set (X ν)}
    {θ : Π _ : ι, (Π μ, X μ) → EReal}
    {Xmap : Π ν, (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν)}
    (hsub : ∀ ν z, Xmap ν z ⊆ K ν) :
    gnepSet θ Xmap =
      {x | (∀ ν, x ν ∈ K ν) ∧
        ∀ ν, x ν ∈ gnepBestResponse ν (θ ν) (Xmap ν) (otherPlayers ν x)} := by
  ext x
  exact ⟨fun hx ↦ ⟨mem_K_of_mem_gnepSet hsub hx, hx⟩, fun hx ↦ hx.2⟩

/-- Graph-intersection formula
$\mathrm{GNEP}(\{\theta_\nu, X_\nu\}_\nu) = \bigcap_\nu \mathrm{gph}\, S_\nu$, expressed via the
profile decomposition $x \mapsto (x_{-\nu}, x_\nu)$ for each player `ν`. -/
theorem gnepSet_eq_iInter_graph
    {θ : Π _ : ι, (Π μ, X μ) → EReal}
    {Xmap : Π ν, (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν)} :
    gnepSet θ Xmap =
      ⋂ ν, {x : Π μ, X μ |
        (otherPlayers ν x, x ν) ∈ graphMap (gnepBestResponse ν (θ ν) (Xmap ν))} := by
  ext x
  simp only [mem_gnepSet_iff, mem_iInter, mem_ofPred_eq, mem_graphMap_iff]

/-- The set of Nash equilibria $\mathrm{NEP}(\{\theta_\nu, K_\nu\}_\nu)$: profiles $x$ in
$\prod_\nu K_\nu$ such that for each player `ν`,
$x_\nu \in \arg\max_{a \in K_\nu} \theta_\nu(a, x_{-\nu})$. -/
def nepSet (K : Π ν, Set (X ν)) (θ : Π _ : ι, (Π μ, X μ) → EReal) : Set (Π μ, X μ) :=
  gnepSet θ (fun ν _ ↦ K ν)

lemma nepSet_def (K : Π ν, Set (X ν)) (θ : Π _ : ι, (Π μ, X μ) → EReal) :
    nepSet K θ = gnepSet θ (fun ν _ ↦ K ν) := rfl

lemma mem_nepSet_iff {K : Π ν, Set (X ν)} {θ : Π _ : ι, (Π μ, X μ) → EReal} {x : Π μ, X μ} :
    x ∈ nepSet K θ ↔
      (∀ ν, x ν ∈ K ν) ∧
      ∀ ν, x ν ∈ gnepBestResponse ν (θ ν) (fun _ ↦ K ν) (otherPlayers ν x) :=
  ⟨fun hx ↦ ⟨fun ν ↦ (hx ν).1, hx⟩, fun hx ↦ hx.2⟩

/-- Characterization of Nash equilibria by unilateral deviation inequalities: $x$ belongs to
`nepSet K θ` if and only if $x_\nu \in K_\nu$ and $\theta_\nu(a, x_{-\nu}) \le \theta_\nu(x)$ for
every player `ν` and every $a \in K_\nu$. -/
theorem mem_nepSet_iff_le {K : Π ν, Set (X ν)} {θ : Π _ : ι, (Π μ, X μ) → EReal} {x : Π μ, X μ} :
    x ∈ nepSet K θ ↔
      (∀ ν, x ν ∈ K ν) ∧ ∀ ν, ∀ a ∈ K ν, θ ν (insertPlayer ν a (otherPlayers ν x)) ≤ θ ν x := by
  rw [mem_nepSet_iff]
  refine and_congr_right fun hxK ↦ forall_congr' fun ν ↦ ?_
  simp only [gnepBestResponse_def, mem_solMap_iff, insertPlayer_otherPlayers]
  constructor
  · intro ⟨_, hval⟩ a haK
    rw [hval]
    exact le_valueFn (u := fun a z ↦ θ ν (insertPlayer ν a z)) (Φ := fun _ ↦ K ν) haK
  · intro hmax
    refine ⟨hxK ν, le_antisymm ?_ ?_⟩
    · have hmem := le_valueFn (u := fun a z ↦ θ ν (insertPlayer ν a z)) (Φ := fun _ ↦ K ν)
        (y := otherPlayers ν x) (hxK ν)
      simpa only [insertPlayer_otherPlayers] using hmem
    · exact iSup₂_le fun a haK ↦ hmax a haK

private lemma insertPlayer_otherPlayers_eq_update [DecidableEq ι]
    (ν : ι) (a : X ν) (x : Π μ, X μ) :
    insertPlayer ν a (otherPlayers ν x) = Function.update x ν a := by
  ext μ
  by_cases h : μ = ν
  · subst h; simp
  · simp [h]

/-- Equivalence between `nepSet K θ` and `GameTheory.IsNashEquilibriumOn K θ x` for
`EReal`-valued payoffs. -/
theorem mem_nepSet_iff_isNashEquilibriumOn [DecidableEq ι]
    {K : Π ν, Set (X ν)} {θ : Π _ : ι, (Π μ, X μ) → EReal} {x : Π μ, X μ} :
    x ∈ nepSet K θ ↔ GameTheory.IsNashEquilibriumOn K θ x := by
  rw [mem_nepSet_iff_le, GameTheory.isNashEquilibriumOn_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun ν ↦ forall₂_congr fun a _ ↦ ?_
  rw [insertPlayer_otherPlayers_eq_update]

/-- Equivalence between `nepSet K (fun ν y ↦ (θ ν y : EReal))` and
`GameTheory.IsNashEquilibriumOn K θ x` for real-valued payoffs. -/
theorem mem_nepSet_coe_iff_isNashEquilibriumOn [DecidableEq ι]
    {K : Π ν, Set (X ν)} {θ : Π _ : ι, (Π μ, X μ) → ℝ} {x : Π μ, X μ} :
    x ∈ nepSet K (fun ν y ↦ (θ ν y : EReal)) ↔ GameTheory.IsNashEquilibriumOn K θ x := by
  rw [mem_nepSet_iff_isNashEquilibriumOn, GameTheory.isNashEquilibriumOn_iff,
    GameTheory.isNashEquilibriumOn_iff]
  simp [EReal.coe_le_coe_iff]

end GNEPSetup

section GNEPStability

variable {ι : Type*} {X : ι → Type*}

/-- Continuous convergence of $\theta_\nu^k$ to $\theta_\nu$ implies continuous convergence of the
player-split objective $(x_\nu, x_{-\nu}) \mapsto \theta_\nu^k(x_\nu, x_{-\nu})$. -/
theorem tendstoCont_playerObj [∀ μ, TopologicalSpace (X μ)]
    {ν : ι} {θk : ℕ → (Π μ, X μ) → EReal} {θ : (Π μ, X μ) → EReal}
    (hθ : TendstoCont θk θ) :
    TendstoCont (fun k (p : X ν × Π μ : {μ : ι // μ ≠ ν}, X μ.1) ↦ θk k (insertPlayer ν p.1 p.2))
      (fun p : X ν × Π μ : {μ : ι // μ ≠ ν}, X μ.1 ↦ θ (insertPlayer ν p.1 p.2)) := by
  rintro ⟨a, z⟩ pk hpk
  exact hθ (insertPlayer ν a z) (fun k ↦ insertPlayer ν (pk k).1 (pk k).2)
    ((continuous_insertPlayer ν).continuousAt.tendsto.comp hpk)

variable [∀ μ, MetricSpace (X μ)]

/-- Outer sequential stability of generalized Nash equilibria: if $\theta_\nu^k \xrightarrow{c}
\theta_\nu$ and $X_\nu^k \xrightarrow{c} X_\nu$ for every player `ν` in a finite player set, then
$\limsup_k \mathrm{GNEP}(\{\theta_\nu^k, X_\nu^k\}_\nu) \subseteq
\mathrm{GNEP}(\{\theta_\nu, X_\nu\}_\nu)$. -/
theorem theorem_GNEP1_a [Finite ι]
    {θk : ℕ → Π _ : ι, (Π μ, X μ) → EReal} {θ : Π _ : ι, (Π μ, X μ) → EReal}
    {Xmapk : ℕ → Π ν, (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν)}
    {Xmap : Π ν, (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν)}
    (hθ : ∀ ν, TendstoCont (fun k ↦ θk k ν) (θ ν))
    (hX : ∀ ν, TendstoContMap (fun k ↦ Xmapk k ν) (Xmap ν)) :
    TopologicalSpace.seqSetLimsup (fun k ↦ gnepSet (θk k) (Xmapk k)) ⊆
      gnepSet θ Xmap := by
  intro x hx
  rw [TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq] at hx
  obtain ⟨φ, xj, hφ, hxj, hmem⟩ := hx
  rw [gnepSet_eq_iInter_graph, mem_iInter]
  intro ν
  have hMT0 := theorem_MT0_a
    (uk := fun k a z ↦ θk k ν (insertPlayer ν a z))
    (u := fun a z ↦ θ ν (insertPlayer ν a z))
    (tendstoCont_playerObj (ν := ν) (hθ ν)) (hX ν)
  have hxν_lim : Tendsto (fun j ↦ xj j ν) atTop (𝓝 (x ν)) :=
    (tendsto_insertPlayer_iff.mp hxj).1
  have hxneg_lim : Tendsto (fun j ↦ otherPlayers ν (xj j)) atTop (𝓝 (otherPlayers ν x)) :=
    (tendsto_insertPlayer_iff.mp hxj).2
  have hmem_g :
      x ν ∈ gLimsup (fun k ↦ gnepBestResponse ν (θk k ν) (Xmapk k ν)) (otherPlayers ν x) :=
    mem_gLimsup_iff_exists_subseq.mpr
      ⟨φ, fun j ↦ otherPlayers ν (xj j), fun j ↦ xj j ν, hφ, hxneg_lim, hxν_lim,
        fun j ↦ hmem j ν⟩
  exact hMT0 (otherPlayers ν x) hmem_g

/-- Continuous convergence of marginal player value functions and eventual local boundedness of
best-response multifunctions: on proper metric strategy spaces over a finite player set, if
$\theta_\nu^k \xrightarrow{c} \theta_\nu$, $X_\nu^k \xrightarrow{c} X_\nu$, and $\{X_\nu^k\}$ is
eventually locally bounded for every player `ν`, then $v_\nu^k \xrightarrow{c} v_\nu$ and
$\{S_\nu^k\}$ is eventually locally bounded for every `ν`. -/
theorem theorem_GNEP1_b [Finite ι] [∀ μ, ProperSpace (X μ)]
    {θk : ℕ → Π _ : ι, (Π μ, X μ) → EReal} {θ : Π _ : ι, (Π μ, X μ) → EReal}
    {Xmapk : ℕ → Π ν, (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν)}
    {Xmap : Π ν, (Π μ : {μ : ι // μ ≠ ν}, X μ.1) → Set (X ν)}
    (hθ : ∀ ν, TendstoCont (fun k ↦ θk k ν) (θ ν))
    (hX : ∀ ν, TendstoContMap (fun k ↦ Xmapk k ν) (Xmap ν))
    (helb : ∀ ν, IsElb (fun k ↦ Xmapk k ν)) :
    ∀ ν, TendstoCont (fun k ↦ gnepValue ν (θk k ν) (Xmapk k ν)) (gnepValue ν (θ ν) (Xmap ν)) ∧
      IsElb (fun k ↦ gnepBestResponse ν (θk k ν) (Xmapk k ν)) :=
  fun ν ↦ theorem_MT0_b
    (uk := fun k a z ↦ θk k ν (insertPlayer ν a z))
    (u := fun a z ↦ θ ν (insertPlayer ν a z))
    (tendstoCont_playerObj (ν := ν) (hθ ν)) (hX ν) (helb ν)

/-- Outer sequential stability of Nash equilibria: if $\theta_\nu^k \xrightarrow{c} \theta_\nu$ and
$K_\nu^k \to K_\nu$ in the Painlevé–Kuratowski sense for every player `ν` in a finite player set,
then $\limsup_k \mathrm{NEP}(\{\theta_\nu^k, K_\nu^k\}_\nu) \subseteq
\mathrm{NEP}(\{\theta_\nu, K_\nu\}_\nu)$. -/
theorem cor_nep [Finite ι]
    {Kk : ℕ → Π ν, Set (X ν)} {K : Π ν, Set (X ν)}
    {θk : ℕ → Π _ : ι, (Π μ, X μ) → EReal} {θ : Π _ : ι, (Π μ, X μ) → EReal}
    (hθ : ∀ ν, TendstoCont (fun k ↦ θk k ν) (θ ν))
    (hK : ∀ ν, TendstoPK (fun k ↦ Kk k ν) (K ν)) :
    TopologicalSpace.seqSetLimsup (fun k ↦ nepSet (Kk k) (θk k)) ⊆ nepSet K θ := by
  have hX : ∀ ν, TendstoContMap (fun k (_ : Π μ : {μ : ι // μ ≠ ν}, X μ.1) ↦ Kk k ν)
      (fun _ ↦ K ν) := fun ν _ _ _ ↦ hK ν
  exact theorem_GNEP1_a hθ hX

/-- Outer sequential stability of Nash equilibria stated directly on
`GameTheory.IsNashEquilibriumOn` for real-valued payoff functions. -/
theorem cor_nep_isNashEquilibriumOn [Finite ι] [DecidableEq ι]
    {Kk : ℕ → Π ν, Set (X ν)} {K : Π ν, Set (X ν)}
    {θk : ℕ → Π _ : ι, (Π μ, X μ) → ℝ} {θ : Π _ : ι, (Π μ, X μ) → ℝ}
    (hθ : ∀ ν, TendstoCont (fun k ↦ θk k ν) (θ ν))
    (hK : ∀ ν, TendstoPK (fun k ↦ Kk k ν) (K ν)) :
    TopologicalSpace.seqSetLimsup (fun k ↦ {x | GameTheory.IsNashEquilibriumOn (Kk k) (θk k) x}) ⊆
      {x | GameTheory.IsNashEquilibriumOn K θ x} := by
  have hsub := cor_nep (Kk := Kk) (K := K)
    (θk := fun k ν y ↦ (θk k ν y : EReal)) (θ := fun ν y ↦ (θ ν y : EReal))
    (fun ν ↦ (hθ ν).coe_ereal) hK
  have heq_k : (fun k ↦ {x | GameTheory.IsNashEquilibriumOn (Kk k) (θk k) x}) =
      fun k ↦ nepSet (Kk k) (fun ν y ↦ (θk k ν y : EReal)) := by
    funext k; ext x; exact (mem_nepSet_coe_iff_isNashEquilibriumOn).symm
  have heq : {x | GameTheory.IsNashEquilibriumOn K θ x} =
      nepSet K (fun ν y ↦ (θ ν y : EReal)) := by
    ext x; exact (mem_nepSet_coe_iff_isNashEquilibriumOn).symm
  rwa [heq_k, heq]

end GNEPStability

section Witness

/-- Non-degenerate 2-player coupled-constraint generalized Nash equilibrium witness on
$\mathbb{R}$ verifying joint satisfiability of continuous payoff and feasible-multifunction
convergence, eventual local boundedness, eventual nonempty-valuedness, ambient-box membership,
marginal value convergence, and outer equilibrium stability: players $\nu \in \mathrm{Fin}\ 2$
have ambient sets $K_\nu = [0, 2]$, coupled feasibility
$X_\nu^k(x_{-\nu}) = [0, \max(0, \min(2, 1 - x_{-\nu} + 1/(k+1)))]$, and payoffs
$\theta_\nu^k(x) = -(x_\nu - 1/(k+1))^2 - x_{-\nu}^2$, with $(0, 0)$ an equilibrium in the limit
problem. -/
theorem gnep_witness_two_players :
    let K : Π _ : Fin 2, Set ℝ := fun _ ↦ Set.Icc 0 2
    let θk : ℕ → Π _ : Fin 2, (Π _ : Fin 2, ℝ) → EReal := fun k ν x ↦
      if ν = 0 then ((-((x 0 - 1 / ((k : ℝ) + 1)) ^ 2 + (x 1) ^ 2) : ℝ) : EReal)
      else ((-((x 1 - 1 / ((k : ℝ) + 1)) ^ 2 + (x 0) ^ 2) : ℝ) : EReal)
    let θ : Π _ : Fin 2, (Π _ : Fin 2, ℝ) → EReal := fun ν x ↦
      if ν = 0 then ((-((x 0) ^ 2 + (x 1) ^ 2) : ℝ) : EReal)
      else ((-((x 1) ^ 2 + (x 0) ^ 2) : ℝ) : EReal)
    let Xmapk : ℕ → Π ν : Fin 2, (Π _ : {μ : Fin 2 // μ ≠ ν}, ℝ) → Set ℝ := fun k ν z ↦
      let opp := z ⟨if ν = 0 then 1 else 0, by fin_cases ν <;> decide⟩
      Set.Icc 0 (max 0 (min 2 (1 - opp + 1 / ((k : ℝ) + 1))))
    let Xmap : Π ν : Fin 2, (Π _ : {μ : Fin 2 // μ ≠ ν}, ℝ) → Set ℝ := fun ν z ↦
      let opp := z ⟨if ν = 0 then 1 else 0, by fin_cases ν <;> decide⟩
      Set.Icc 0 (max 0 (min 2 (1 - opp)))
    (∀ ν, TendstoCont (fun k ↦ θk k ν) (θ ν)) ∧
    (∀ ν, TendstoContMap (fun k ↦ Xmapk k ν) (Xmap ν)) ∧
    (∀ ν, IsElb (fun k ↦ Xmapk k ν)) ∧
    (∀ ν, IsEnv (fun k ↦ Xmapk k ν)) ∧
    ((fun _ : Fin 2 ↦ (0 : ℝ)) ∈ gnepSet θ Xmap) ∧
    (∀ x ∈ gnepSet θ Xmap, ∀ ν, x ν ∈ K ν) ∧
    (∀ ν, TendstoCont (fun k ↦ gnepValue ν (θk k ν) (Xmapk k ν))
      (gnepValue ν (θ ν) (Xmap ν))) ∧
    (TopologicalSpace.seqSetLimsup (fun k ↦ gnepSet (θk k) (Xmapk k)) ⊆ gnepSet θ Xmap) := by
  intro K θk θ Xmapk Xmap
  have hsubk : ∀ k ν z, Xmapk k ν z ⊆ K ν := fun k ν z x hx ↦ by
    dsimp [Xmapk] at hx
    dsimp [K]
    exact ⟨hx.1, hx.2.trans (max_le (by norm_num) (min_le_left _ _))⟩
  have hsub : ∀ ν z, Xmap ν z ⊆ K ν := fun ν z x hx ↦ by
    dsimp [Xmap] at hx
    dsimp [K]
    exact ⟨hx.1, hx.2.trans (max_le (by norm_num) (min_le_left _ _))⟩
  have hθ : ∀ ν, TendstoCont (fun k ↦ θk k ν) (θ ν) := fun ν x xk hxk ↦ by
    have hk0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hx0 : Tendsto (fun k ↦ xk k 0) atTop (𝓝 (x 0)) :=
      (continuous_apply 0).continuousAt.tendsto.comp hxk
    have hx1 : Tendsto (fun k ↦ xk k 1) atTop (𝓝 (x 1)) :=
      (continuous_apply 1).continuousAt.tendsto.comp hxk
    fin_cases ν
    · refine EReal.tendsto_coe.mpr ?_
      have ht := (((hx0.sub hk0).pow 2).add (hx1.pow 2)).neg
      simpa [θk, θ] using ht
    · refine EReal.tendsto_coe.mpr ?_
      have ht := (((hx1.sub hk0).pow 2).add (hx0.pow 2)).neg
      simpa [θk, θ] using ht
  have hX : ∀ ν, TendstoContMap (fun k ↦ Xmapk k ν) (Xmap ν) := fun ν z zk hzk ↦ by
    let idx : {μ : Fin 2 // μ ≠ ν} := ⟨if ν = 0 then 1 else 0, by fin_cases ν <;> decide⟩
    have hopp : Tendsto (fun k ↦ zk k idx) atTop (𝓝 (z idx)) :=
      (continuous_apply idx).continuousAt.tendsto.comp hzk
    have htop_lim : Tendsto
        (fun k ↦ max 0 (min 2 (1 - zk k idx + 1 / ((k : ℝ) + 1))))
        atTop (𝓝 (max 0 (min 2 (1 - z idx)))) := by
      have ht1 : Tendsto (fun k ↦ (1 : ℝ) - zk k idx) atTop (𝓝 (1 - z idx)) :=
        tendsto_const_nhds.sub hopp
      have ht2 : Tendsto (fun k ↦ (1 : ℝ) - zk k idx + 1 / ((k : ℝ) + 1)) atTop
          (𝓝 (1 - z idx + 0)) := ht1.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at ht2
      exact (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := (2 : ℝ))).min ht2)
    rw [tendstoPK_iff_subset]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨φ, xj, hφ, hxj, hmem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
      have h0 : 0 ≤ x := le_of_tendsto_of_tendsto tendsto_const_nhds hxj
        (Eventually.of_forall fun j ↦ (hmem j).1)
      have hle : x ≤ max 0 (min 2 (1 - z idx)) :=
        le_of_tendsto_of_tendsto hxj (htop_lim.comp hφ.tendsto_atTop)
          (Eventually.of_forall fun j ↦ (hmem j).2)
      exact ⟨h0, hle⟩
    · have hx0 : 0 ≤ x := hx.1
      have hx_top : x ≤ max 0 (min 2 (1 - z idx)) := hx.2
      let b : ℕ → ℝ := fun k ↦ max 0 (min 2 (1 - zk k idx + 1 / ((k : ℝ) + 1)))
      let xk : ℕ → ℝ := fun k ↦ min x (b k)
      have hxk_t : Tendsto xk atTop (𝓝 x) := by
        have hmin := (tendsto_const_nhds (x := x)).min htop_lim
        rwa [min_eq_left hx_top] at hmin
      refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
        ⟨xk, hxk_t, Eventually.of_forall fun k ↦ ?_⟩
      exact ⟨le_min hx0 (le_max_left _ _), min_le_right _ _⟩
  have helb : ∀ ν, IsElb (fun k ↦ Xmapk k ν) := fun ν _ _ _ ↦ by
    refine ⟨0, (Metric.isBounded_Icc (0 : ℝ) 2).subset ?_⟩
    rintro x hx
    obtain ⟨k, -, hxk⟩ := mem_iUnion₂.mp hx
    exact hsubk k ν _ hxk
  have henv : ∀ ν, IsEnv (fun k ↦ Xmapk k ν) := fun ν ↦
    ⟨0, fun k _ z ↦ ⟨0, ⟨le_rfl, le_max_left _ _⟩⟩⟩
  have h0_in : (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ gnepSet θ Xmap := by
    intro ν
    have h0_mem : (0 : ℝ) ∈ Xmap ν (otherPlayers ν (fun _ ↦ (0 : ℝ))) :=
      ⟨le_rfl, le_max_left _ _⟩
    have hval : gnepValue ν (θ ν) (Xmap ν) (otherPlayers ν (fun _ ↦ (0 : ℝ))) = 0 := by
      refine le_antisymm (iSup₂_le fun a _ ↦ ?_) ?_
      · change θ ν (insertPlayer ν a (otherPlayers ν (fun _ ↦ (0 : ℝ)))) ≤ 0
        fin_cases ν <;> dsimp [θ] <;>
          exact EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      · have heq0 : θ ν (insertPlayer ν 0 (otherPlayers ν (fun _ ↦ (0 : ℝ)))) = 0 := by
          have hi : insertPlayer ν 0 (otherPlayers ν (fun _ : Fin 2 ↦ (0 : ℝ))) =
              fun _ ↦ (0 : ℝ) := insertPlayer_otherPlayers ν (fun _ ↦ (0 : ℝ))
          rw [hi]
          fin_cases ν <;> simp [θ]
        calc (0 : EReal) = θ ν (insertPlayer ν 0 (otherPlayers ν (fun _ ↦ (0 : ℝ)))) := heq0.symm
          _ ≤ gnepValue ν (θ ν) (Xmap ν) (otherPlayers ν (fun _ ↦ (0 : ℝ))) :=
            le_valueFn (u := fun a z ↦ θ ν (insertPlayer ν a z)) (Φ := Xmap ν) h0_mem
    refine ⟨h0_mem, ?_⟩
    change θ ν (insertPlayer ν 0 (otherPlayers ν (fun _ ↦ (0 : ℝ)))) =
      gnepValue ν (θ ν) (Xmap ν) (otherPlayers ν (fun _ ↦ (0 : ℝ)))
    have hi : insertPlayer ν 0 (otherPlayers ν (fun _ : Fin 2 ↦ (0 : ℝ))) =
        fun _ ↦ (0 : ℝ) := insertPlayer_otherPlayers ν (fun _ ↦ (0 : ℝ))
    rw [hval, hi]
    fin_cases ν <;> simp [θ]
  exact ⟨hθ, hX, helb, henv, h0_in, fun _ hx ↦ mem_K_of_mem_gnepSet hsub hx,
    fun ν ↦ (theorem_GNEP1_b hθ hX helb ν).1, theorem_GNEP1_a hθ hX⟩

/-- Non-degenerate heterogeneous Euclidean 2-player coupled-constraint generalized Nash
equilibrium witness on proper dependent strategy spaces
`X ν = EuclideanSpace ℝ (Fin (![1, 2] ν))` ($\mathbb{R}^1 \times \mathbb{R}^2$), verifying joint
satisfiability of continuous payoff and closed-ball feasible-multifunction convergence, eventual
local boundedness, eventual nonempty-valuedness, ambient-box membership, marginal value
convergence, and outer equilibrium stability. -/
theorem gnep_witness_euclidean :
    let n : Fin 2 → ℕ := ![1, 2]
    let X : Fin 2 → Type := fun ν ↦ EuclideanSpace ℝ (Fin (n ν))
    let K : Π ν : Fin 2, Set (X ν) := fun ν ↦ Metric.closedBall (0 : X ν) 2
    let θk : ℕ → Π _ : Fin 2, (Π μ, X μ) → EReal := fun k ν x ↦
      ((-((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + 1 / ((k : ℝ) + 1) * ‖x ν‖) : ℝ) : EReal)
    let θ : Π _ : Fin 2, (Π μ, X μ) → EReal := fun _ x ↦
      ((-((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)) : ℝ) : EReal)
    let Xmapk : ℕ → Π ν : Fin 2, (Π μ : {μ : Fin 2 // μ ≠ ν}, X μ.1) → Set (X ν) :=
      fun k ν z ↦
        let opp : ℝ := if h : ν = 0 then ‖z ⟨1, by rw [h]; decide⟩‖ else ‖z ⟨0, Ne.symm h⟩‖
        Metric.closedBall (0 : X ν) (max 0 (min 2 (1 - opp + 1 / ((k : ℝ) + 1))))
    let Xmap : Π ν : Fin 2, (Π μ : {μ : Fin 2 // μ ≠ ν}, X μ.1) → Set (X ν) :=
      fun ν z ↦
        let opp : ℝ := if h : ν = 0 then ‖z ⟨1, by rw [h]; decide⟩‖ else ‖z ⟨0, Ne.symm h⟩‖
        Metric.closedBall (0 : X ν) (max 0 (min 2 (1 - opp)))
    (∀ ν, TendstoCont (fun k ↦ θk k ν) (θ ν)) ∧
    (∀ ν, TendstoContMap (fun k ↦ Xmapk k ν) (Xmap ν)) ∧
    (∀ ν, IsElb (fun k ↦ Xmapk k ν)) ∧
    (∀ ν, IsEnv (fun k ↦ Xmapk k ν)) ∧
    ((fun ν : Fin 2 ↦ (0 : X ν)) ∈ gnepSet θ Xmap) ∧
    (∀ x ∈ gnepSet θ Xmap, ∀ ν, x ν ∈ K ν) ∧
    (∀ ν, TendstoCont (fun k ↦ gnepValue ν (θk k ν) (Xmapk k ν))
      (gnepValue ν (θ ν) (Xmap ν))) ∧
    (TopologicalSpace.seqSetLimsup (fun k ↦ gnepSet (θk k) (Xmapk k)) ⊆ gnepSet θ Xmap) := by
  intro n X K θk θ Xmapk Xmap
  have hsubk : ∀ k ν z, Xmapk k ν z ⊆ K ν := fun _ _ _ ↦
    Metric.closedBall_subset_closedBall (max_le (by norm_num) (min_le_left _ _))
  have hsub : ∀ ν z, Xmap ν z ⊆ K ν := fun _ _ ↦
    Metric.closedBall_subset_closedBall (max_le (by norm_num) (min_le_left _ _))
  have hθ : ∀ ν, TendstoCont (fun k ↦ θk k ν) (θ ν) := fun ν x xk hxk ↦ by
    have hk0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hx0 : Tendsto (fun k ↦ ‖xk k 0‖) atTop (𝓝 ‖x 0‖) :=
      ((continuous_apply 0).continuousAt.tendsto.comp hxk).norm
    have hx1 : Tendsto (fun k ↦ ‖xk k 1‖) atTop (𝓝 ‖x 1‖) :=
      ((continuous_apply 1).continuousAt.tendsto.comp hxk).norm
    have hxν : Tendsto (fun k ↦ ‖xk k ν‖) atTop (𝓝 ‖x ν‖) :=
      ((continuous_apply ν).continuousAt.tendsto.comp hxk).norm
    refine EReal.tendsto_coe.mpr ?_
    have ht := (((hx0.pow 2).add (hx1.pow 2)).add (hk0.mul hxν)).neg
    simpa [θk, θ] using ht
  have hX : ∀ ν, TendstoContMap (fun k ↦ Xmapk k ν) (Xmap ν) := fun ν z zk hzk ↦ by
    let oppFn : (Π μ : {μ : Fin 2 // μ ≠ ν}, X μ.1) → ℝ := fun w ↦
      if h : ν = 0 then ‖w ⟨1, by rw [h]; decide⟩‖ else ‖w ⟨0, Ne.symm h⟩‖
    have hopp_cont : Continuous oppFn := by
      fin_cases ν
      · simpa [oppFn] using (continuous_apply (⟨1, by decide⟩ : {μ : Fin 2 // μ ≠ 0})).norm
      · simpa [oppFn] using (continuous_apply (⟨0, by decide⟩ : {μ : Fin 2 // μ ≠ 1})).norm
    have hopp : Tendsto (fun k ↦ oppFn (zk k)) atTop (𝓝 (oppFn z)) :=
      hopp_cont.continuousAt.tendsto.comp hzk
    let b : ℕ → ℝ := fun k ↦ max 0 (min 2 (1 - oppFn (zk k) + 1 / ((k : ℝ) + 1)))
    let r : ℝ := max 0 (min 2 (1 - oppFn z))
    have htop_lim : Tendsto b atTop (𝓝 r) := by
      have ht1 : Tendsto (fun k ↦ (1 : ℝ) - oppFn (zk k)) atTop (𝓝 (1 - oppFn z)) :=
        tendsto_const_nhds.sub hopp
      have ht2 : Tendsto (fun k ↦ (1 : ℝ) - oppFn (zk k) + 1 / ((k : ℝ) + 1)) atTop
          (𝓝 (1 - oppFn z + 0)) := ht1.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at ht2
      exact (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := (2 : ℝ))).min ht2)
    rw [tendstoPK_iff_subset]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨φ, xj, hφ, hxj, hmem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
      have hle : ‖x‖ ≤ r :=
        le_of_tendsto_of_tendsto (continuous_norm.continuousAt.tendsto.comp hxj)
          (htop_lim.comp hφ.tendsto_atTop)
          (Eventually.of_forall fun j ↦ mem_closedBall_zero_iff.mp (hmem j))
      exact mem_closedBall_zero_iff.mpr hle
    · have hnorm_le : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
      by_cases hx0 : x = 0
      · subst hx0
        exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
          ⟨fun _ ↦ 0, tendsto_const_nhds,
            Eventually.of_forall fun k ↦ Metric.mem_closedBall_self (le_max_left 0 _)⟩
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let xk : ℕ → X ν := fun k ↦ (min (1 : ℝ) (b k / ‖x‖)) • x
        have hxk_t : Tendsto xk atTop (𝓝 x) := by
          have ht_div : Tendsto (fun k ↦ b k / ‖x‖) atTop (𝓝 (r / ‖x‖)) :=
            htop_lim.div_const ‖x‖
          have ht_min : Tendsto (fun k ↦ min (1 : ℝ) (b k / ‖x‖)) atTop
              (𝓝 (min (1 : ℝ) (r / ‖x‖))) := (tendsto_const_nhds (x := (1 : ℝ))).min ht_div
          rw [min_eq_left ((one_le_div hnorm_pos).mpr hnorm_le)] at ht_min
          simpa using ht_min.smul_const x
        refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
          ⟨xk, hxk_t, Eventually.of_forall fun k ↦ mem_closedBall_zero_iff.mpr ?_⟩
        have hb_nonneg : 0 ≤ b k := le_max_left 0 _
        have hc_nonneg : 0 ≤ min (1 : ℝ) (b k / ‖x‖) :=
          le_min zero_le_one (div_nonneg hb_nonneg hnorm_pos.le)
        calc ‖xk k‖ = |min (1 : ℝ) (b k / ‖x‖)| * ‖x‖ := norm_smul _ _
          _ = min (1 : ℝ) (b k / ‖x‖) * ‖x‖ := by rw [abs_of_nonneg hc_nonneg]
          _ ≤ (b k / ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
          _ = b k := div_mul_cancel₀ (b k) hnorm_pos.ne'
  have helb : ∀ ν, IsElb (fun k ↦ Xmapk k ν) := fun ν _ _ _ ↦ by
    refine ⟨0, (Metric.isBounded_closedBall (x := (0 : X ν)) (r := 2)).subset ?_⟩
    rintro x hx
    obtain ⟨k, -, hxk⟩ := mem_iUnion₂.mp hx
    exact hsubk k ν _ hxk
  have henv : ∀ ν, IsEnv (fun k ↦ Xmapk k ν) := fun ν ↦
    ⟨0, fun k _ _ ↦ ⟨0, Metric.mem_closedBall_self (le_max_left 0 _)⟩⟩
  have h0_in : (fun ν : Fin 2 ↦ (0 : X ν)) ∈ gnepSet θ Xmap := by
    intro ν
    let z0 : Π μ : Fin 2, X μ := fun _ ↦ 0
    have h0_mem : (0 : X ν) ∈ Xmap ν (otherPlayers ν z0) :=
      Metric.mem_closedBall_self (le_max_left 0 _)
    have h0_eq : θ ν (insertPlayer ν (0 : X ν) (otherPlayers ν z0)) = 0 := by
      rw [insertPlayer_otherPlayers ν z0]
      simp [θ, z0]
    have hval : gnepValue ν (θ ν) (Xmap ν) (otherPlayers ν z0) = 0 := by
      refine le_antisymm (iSup₂_le fun a _ ↦ ?_) ?_
      · change θ ν (insertPlayer ν a (otherPlayers ν z0)) ≤ 0
        exact EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      · calc (0 : EReal) = θ ν (insertPlayer ν (0 : X ν) (otherPlayers ν z0)) := h0_eq.symm
          _ ≤ gnepValue ν (θ ν) (Xmap ν) (otherPlayers ν z0) :=
            le_valueFn (u := fun a z ↦ θ ν (insertPlayer ν a z)) (Φ := Xmap ν) h0_mem
    refine ⟨h0_mem, ?_⟩
    change θ ν (insertPlayer ν (0 : X ν) (otherPlayers ν z0)) =
      gnepValue ν (θ ν) (Xmap ν) (otherPlayers ν z0)
    rw [h0_eq, hval]
  exact ⟨hθ, hX, helb, henv, h0_in, fun _ hx ↦ mem_K_of_mem_gnepSet hsub hx,
    fun ν ↦ (theorem_GNEP1_b hθ hX helb ν).1, theorem_GNEP1_a hθ hX⟩

end Witness

end Papers.arxiv_2608_25789
