module

public import Arratia.OnePrime
public import Arratia.LastTwoHall
public import Arratia.LastTwoLift

@[expose] public section

/-!
# A rational coupling with deletion of one of the last two factors

M = ω.1 has the full independent geometric source law. The longest
increasing prime prefix of M with product at most n has product J.
N = ω.2 is uniform. When N > 1, deleting one of its last two factors
leaves an initial segment of the word of J, hence also of M. On prime
inputs one deletes that prime. If N = 1 the multiplier is 1.

We prove existence by Hall's inequalities on the prefix tree. The
theorem does not prescribe probabilities for the choice of factor.
-/
namespace Arratia
open Prefix Probability Geometric LastTwo

theorem lastTwoCoupling (n : ℕ) (hn : 0 < n) :
    ∃ μ : PMF (ℕ × ℕ),
      IsCoupling μ (sourceLaw n) (uniformInitial n hn) ∧
      HasRationalMass μ ∧ Supported (deletionEvent n) μ ∧
      IsCoupling (project n μ) ((sourceLaw n).map (finiteSource n)) (uniformInitial n hn) ∧
      HasRationalMass (project n μ) ∧ Supported (fun j k => allowed k j) (project n μ) :=
  LastTwo.lift n hn (hall_of_triangle n hn
    (fun p m hp hpm _ => master_all p hp m (by exact_mod_cast hpm)))

end Arratia
