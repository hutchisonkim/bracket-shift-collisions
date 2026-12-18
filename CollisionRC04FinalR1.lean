module

public import CollisionRC04WR1
public import CollisionRC04CR1

@[expose] public section
namespace CollisionRC04FinalR1
theorem weight_correct : CollisionR05.WeightCorrect :=
  CollisionRC04WR1.weight_correct

theorem count_correct : CollisionR05.CountCorrect :=
  CollisionRC04CR1.count_correct_of_weight weight_correct
end CollisionRC04FinalR1




end
