import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
The graph invariants follow the TrureTuring formalization of Cazenave's
Conjecture 4 (Apache-2.0).
-/

/-- Adjacency eigenvalues in decreasing algebraic order, with multiplicity. -/
noncomputable def CazenaveConjecture4.adjEig {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (i : Fin n) : ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- Ordinary Laplacian eigenvalues in decreasing order, with multiplicity. -/
noncomputable def CazenaveConjecture4.lapEig {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (i : Fin n) : ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- Randić index summed over the unordered edges of the graph. -/
noncomputable def CazenaveConjecture4.randic {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  Finset.sum G.edgeFinset (fun e =>
    Sym2.lift
      ⟨fun u v : Fin n => 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)),
        fun u v => congrArg (fun t : ℝ => 1 / Real.sqrt t)
          (mul_comm (G.degree u : ℝ) (G.degree v : ℝ))⟩ e)

/-- Cazenave's Conjecture 4 (corpus entry 112951) for every graph order at least two. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj],
    G.Connected →
      CazenaveConjecture4.adjEig G (0 : Fin (n + 2)) ≤
        CazenaveConjecture4.randic G + CazenaveConjecture4.lapEig G (1 : Fin (n + 2))
