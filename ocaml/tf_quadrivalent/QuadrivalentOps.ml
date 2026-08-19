open AbstractionCombination
open Backward
open Quadrivalent

type qv_result1 = nb_quadrivalent unary_result

type qv_result2 = (nb_quadrivalent, nb_quadrivalent) binary_result

module Boolean_Forward =
 struct
  (** val andb : quadrivalent -> quadrivalent -> quadrivalent **)

  let andb x y =
    match x with
    | QBottom -> QBottom
    | QTrue -> (match y with
                | QBottom -> QBottom
                | QFalse -> QFalse
                | _ -> y)
    | QFalse -> (match y with
                 | QBottom -> QBottom
                 | _ -> QFalse)
    | QTop -> (match y with
               | QTrue -> x
               | x0 -> x0)

  (** val orb : quadrivalent -> quadrivalent -> quadrivalent **)

  let orb x y =
    match x with
    | QBottom -> QBottom
    | QTrue -> (match y with
                | QBottom -> QBottom
                | _ -> QTrue)
    | QFalse -> (match y with
                 | QBottom -> QBottom
                 | QTrue -> QTrue
                 | _ -> y)
    | QTop -> (match y with
               | QFalse -> x
               | x0 -> x0)

  (** val negb : quadrivalent -> quadrivalent **)

  let negb = function
  | QTrue -> QFalse
  | QFalse -> QTrue
  | x0 -> x0

  (** val xorb : quadrivalent -> quadrivalent -> quadrivalent **)

  let xorb x y =
    match x with
    | QBottom -> QBottom
    | QTrue ->
      (match y with
       | QBottom -> QBottom
       | QFalse -> x
       | _ -> (match y with
               | QTrue -> QFalse
               | QFalse -> QTrue
               | x0 -> x0))
    | QFalse -> (match y with
                 | QBottom -> QBottom
                 | _ -> y)
    | QTop ->
      (match y with
       | QTrue -> (match x with
                   | QTrue -> QFalse
                   | QFalse -> QTrue
                   | x0 -> x0)
       | QFalse -> x
       | x0 -> x0)
 end

module Boolean_Backward =
 struct
  (** val negb : nb_quadrivalent -> nb_quadrivalent -> qv_result1 **)

  let negb a1 a0 =
    match a1 with
    | QBottom -> WithBottom.Bot
    | QTrue ->
      (match a0 with
       | QBottom -> WithBottom.Bot
       | QTrue -> WithBottom.Bot
       | _ -> WithBottom.NotBot None)
    | QFalse ->
      (match a0 with
       | QBottom -> WithBottom.Bot
       | QFalse -> WithBottom.Bot
       | _ -> WithBottom.NotBot None)
    | QTop ->
      (match a0 with
       | QBottom -> WithBottom.Bot
       | QTrue -> WithBottom.NotBot (Some nb_qfalse)
       | QFalse -> WithBottom.NotBot (Some nb_qtrue)
       | QTop -> WithBottom.NotBot None)

  (** val andb :
      nb_quadrivalent -> nb_quadrivalent -> nb_quadrivalent -> qv_result2 **)

  let andb a2 a1 a0 =
    match a2 with
    | QBottom -> WithBottom.Bot
    | QTrue ->
      (match a1 with
       | QBottom -> WithBottom.Bot
       | QTrue ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QFalse -> WithBottom.Bot
          | _ -> WithBottom.NotBot (None, None))
       | QFalse ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.Bot
          | _ -> WithBottom.NotBot (None, None))
       | QTop ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.NotBot (None, (Some nb_qtrue))
          | QFalse -> WithBottom.NotBot (None, (Some nb_qfalse))
          | QTop -> WithBottom.NotBot (None, None)))
    | QFalse ->
      (match a1 with
       | QBottom -> WithBottom.Bot
       | _ ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.Bot
          | _ -> WithBottom.NotBot (None, None)))
    | QTop ->
      (match a1 with
       | QBottom -> WithBottom.Bot
       | QTrue ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.NotBot ((Some nb_qtrue), None)
          | QFalse -> WithBottom.NotBot ((Some nb_qfalse), None)
          | QTop -> WithBottom.NotBot (None, None))
       | QFalse ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.Bot
          | _ -> WithBottom.NotBot (None, None))
       | QTop ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.NotBot ((Some nb_qtrue), (Some nb_qtrue))
          | _ -> WithBottom.NotBot (None, None)))

  (** val orb :
      nb_quadrivalent -> nb_quadrivalent -> nb_quadrivalent -> qv_result2 **)

  let orb a2 a1 a0 =
    match a2 with
    | QBottom -> WithBottom.Bot
    | QTrue ->
      (match a1 with
       | QBottom -> WithBottom.Bot
       | _ ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QFalse -> WithBottom.Bot
          | _ -> WithBottom.NotBot (None, None)))
    | QFalse ->
      (match a1 with
       | QBottom -> WithBottom.Bot
       | QTrue ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QFalse -> WithBottom.Bot
          | _ -> WithBottom.NotBot (None, None))
       | QFalse ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.Bot
          | _ -> WithBottom.NotBot (None, None))
       | QTop ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.NotBot (None, (Some nb_qtrue))
          | QFalse -> WithBottom.NotBot (None, (Some nb_qfalse))
          | QTop -> WithBottom.NotBot (None, None)))
    | QTop ->
      (match a1 with
       | QBottom -> WithBottom.Bot
       | QTrue ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QFalse -> WithBottom.Bot
          | _ -> WithBottom.NotBot (None, None))
       | QFalse ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.NotBot ((Some nb_qtrue), None)
          | QFalse -> WithBottom.NotBot ((Some nb_qfalse), None)
          | QTop -> WithBottom.NotBot (None, None))
       | QTop ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QFalse -> WithBottom.NotBot ((Some nb_qfalse), (Some nb_qfalse))
          | _ -> WithBottom.NotBot (None, None)))

  (** val xorb :
      nb_quadrivalent -> nb_quadrivalent -> nb_quadrivalent -> qv_result2 **)

  let xorb a2 a1 a0 =
    match a2 with
    | QBottom -> WithBottom.Bot
    | QTrue ->
      (match a1 with
       | QBottom -> WithBottom.Bot
       | QTrue ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.Bot
          | _ -> WithBottom.NotBot (None, None))
       | QFalse ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QFalse -> WithBottom.Bot
          | _ -> WithBottom.NotBot (None, None))
       | QTop ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.NotBot (None, (Some nb_qfalse))
          | QFalse -> WithBottom.NotBot (None, (Some nb_qtrue))
          | QTop -> WithBottom.NotBot (None, None)))
    | QFalse ->
      (match a1 with
       | QBottom -> WithBottom.Bot
       | QTrue ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QFalse -> WithBottom.Bot
          | _ -> WithBottom.NotBot (None, None))
       | QFalse ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.Bot
          | _ -> WithBottom.NotBot (None, None))
       | QTop ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.NotBot (None, (Some nb_qtrue))
          | QFalse -> WithBottom.NotBot (None, (Some nb_qfalse))
          | QTop -> WithBottom.NotBot (None, None)))
    | QTop ->
      (match a1 with
       | QBottom -> WithBottom.Bot
       | QTrue ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.NotBot ((Some nb_qfalse), None)
          | QFalse -> WithBottom.NotBot ((Some nb_qtrue), None)
          | QTop -> WithBottom.NotBot (None, None))
       | QFalse ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | QTrue -> WithBottom.NotBot ((Some nb_qtrue), None)
          | QFalse -> WithBottom.NotBot ((Some nb_qfalse), None)
          | QTop -> WithBottom.NotBot (None, None))
       | QTop ->
         (match a0 with
          | QBottom -> WithBottom.Bot
          | _ -> WithBottom.NotBot (None, None)))
 end
