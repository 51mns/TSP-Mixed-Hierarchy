import Mathlib.Data.Fin.Basic

namespace AIMath.TSP
universe u

def pathTrackLabels {k : ℕ} (Link : Fin (k + 1) → Type u)
    (step : (i : Fin k) → Link i.castSucc ≃ Link i.succ)
    (initial : Fin 2 ≃ Link 0) :
    (i : Fin (k + 1)) → Fin 2 ≃ Link i :=
  Fin.induction initial (fun i previous => previous.trans (step i))

theorem pathTrackLabels_step {k : ℕ} (Link : Fin (k + 1) → Type u)
    (step : (i : Fin k) → Link i.castSucc ≃ Link i.succ)
    (initial : Fin 2 ≃ Link 0) (i : Fin k) (track : Fin 2) :
    pathTrackLabels Link step initial i.succ track =
      step i (pathTrackLabels Link step initial i.castSucc track) := by
  simp [pathTrackLabels]

/-- Each shared link receives one ordering. Child row names may be permuted. -/
theorem simultaneous_path_track_orderings {k : ℕ}
    (Link : Fin (k + 1) → Type u)
    (left : (i : Fin k) → Fin 2 ≃ Link i.castSucc)
    (right : (i : Fin k) → Fin 2 ≃ Link i.succ)
    (initial : Fin 2 ≃ Link 0) :
    ∃ labels : (i : Fin (k + 1)) → Fin 2 ≃ Link i,
      ∃ rowNames : Fin k → Equiv.Perm (Fin 2),
        labels 0 = initial ∧ ∀ i track,
          labels i.castSucc track = left i (rowNames i track) ∧
          labels i.succ track = right i (rowNames i track) := by
  let step (i : Fin k) := (left i).symm.trans (right i)
  let labels := pathTrackLabels Link step initial
  let rowNames (i : Fin k) :=
    (labels i.castSucc).trans (left i).symm
  refine ⟨labels, rowNames, rfl, ?_⟩
  intro i track
  constructor
  · simp [rowNames]
  · exact pathTrackLabels_step Link step initial i track

end AIMath.TSP

#print axioms AIMath.TSP.simultaneous_path_track_orderings
