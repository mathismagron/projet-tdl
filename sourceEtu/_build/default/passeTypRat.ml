(* Module de la passe de typage *)
(* doit être conforme à l'interface Passe *)
open Tds
open Exceptions
open Ast
open Type

type t1 = Ast.AstTds.programme
type t2 = Ast.AstType.programme

(* analyse_type_expression : AstTds.expression -> (typ * AstType.expression) *)
(* Paramètre e : l'expression à analyser *)
(* Vérifie le bon typage et tranforme l'expression
en une expression de type AstType.expression *)
(* Erreur si mauvais typage *)
let rec analyse_type_expression e =
  match e with
  | AstTds.AppelFonction (info, le) ->
    begin
      match info_ast_to_info info with
      | InfoFun (_, tr, tp) ->
        (* Analyser les paramètres et récupérer leurs types *)
        let nle = List.map analyse_type_expression le in
        let (types_params, exprs) = List.split nle in
        (* Vérifier la compatibilité des types des paramètres *)
        if est_compatible_list types_params tp then
          (tr, AstType.AppelFonction (info, exprs))
        else
          raise (TypesParametresInattendus (types_params, tp))
      | _ -> failwith "Erreur typage"
    end
  | AstTds.Ident info ->
    begin
      match info_ast_to_info info with
      | InfoVar (_, t, _, _) -> (t, AstType.Ident info)
      | _ -> failwith "Erreur typage"
    end
  | AstTds.Booleen b -> (Bool, AstType.Booleen b)
  | AstTds.Entier i -> (Int, AstType.Entier i)
  | AstTds.Unaire (op, e1) ->
    let (te1, ne1) = analyse_type_expression e1 in
    begin
      match op with
      | AstSyntax.Numerateur ->
        if est_compatible te1 Rat then
          (Int, AstType.Unaire (AstType.Numerateur, ne1))
        else
          raise (TypeInattendu (te1, Rat))
      | AstSyntax.Denominateur ->
        if est_compatible te1 Rat then
          (Int, AstType.Unaire (AstType.Denominateur, ne1))
        else
          raise (TypeInattendu (te1, Rat))
    end
  | AstTds.Binaire (op, e1, e2) ->
    let (te1, ne1) = analyse_type_expression e1 in
    let (te2, ne2) = analyse_type_expression e2 in
    begin
      match op with
      | AstSyntax.Fraction ->
        if est_compatible te1 Int && est_compatible te2 Int then
          (Rat, AstType.Binaire (AstType.Fraction, ne1, ne2))
        else
          raise (TypeBinaireInattendu (op, te1, te2))
      | AstSyntax.Plus ->
        if est_compatible te1 Int && est_compatible te2 Int then
          (Int, AstType.Binaire (AstType.PlusInt, ne1, ne2))
        else if est_compatible te1 Rat && est_compatible te2 Rat then
          (Rat, AstType.Binaire (AstType.PlusRat, ne1, ne2))
        else
          raise (TypeBinaireInattendu (op, te1, te2))
      | AstSyntax.Mult ->
        if est_compatible te1 Int && est_compatible te2 Int then
          (Int, AstType.Binaire (AstType.MultInt, ne1, ne2))
        else if est_compatible te1 Rat && est_compatible te2 Rat then
          (Rat, AstType.Binaire (AstType.MultRat, ne1, ne2))
        else
          raise (TypeBinaireInattendu (op, te1, te2))
      | AstSyntax.Equ ->
        if est_compatible te1 Int && est_compatible te2 Int then
          (Bool, AstType.Binaire (AstType.EquInt, ne1, ne2))
        else if est_compatible te1 Bool && est_compatible te2 Bool then
          (Bool, AstType.Binaire (AstType.EquBool, ne1, ne2))
        else
          raise (TypeBinaireInattendu (op, te1, te2))
      | AstSyntax.Inf ->
        if est_compatible te1 Int && est_compatible te2 Int then
          (Bool, AstType.Binaire (AstType.Inf, ne1, ne2))
        else
          raise (TypeBinaireInattendu (op, te1, te2))
    end


(* analyse_type_instruction : AstTds.instruction -> AstType.instruction *)
(* Paramètre i : l'instruction à analyser *)
(* Vérifie le bon typage et tranforme l'instruction
en une instruction de type AstType.instruction *)
(* Erreur si mauvais typage *)
let rec analyse_type_instruction i =
  match i with
  | AstTds.Declaration (t, info, e) ->
    let (te, ne) = analyse_type_expression e in
    if est_compatible te t then
      begin
        modifier_type_variable t info;
        AstType.Declaration (info, ne)
      end
    else
      raise (TypeInattendu (te, t))
  | AstTds.Affectation (info, e) ->
    let (te, ne) = analyse_type_expression e in
    begin
      match info_ast_to_info info with
      | InfoVar (_, t, _, _) ->
        if est_compatible te t then
          AstType.Affectation (info, ne)
        else
          raise (TypeInattendu (te, t))
      | _ -> failwith "Erreur typage"
    end
  | AstTds.Affichage e ->
    let (te, ne) = analyse_type_expression e in
    begin
      match te with
      | Int -> AstType.AffichageInt ne
      | Bool -> AstType.AffichageBool ne
      | Rat -> AstType.AffichageRat ne
      | Undefined -> failwith "Erreur typage"
    end
  | AstTds.Conditionnelle (c, bt, be) ->
    let (tc, nc) = analyse_type_expression c in
    if est_compatible tc Bool then
      let nbt = analyse_type_bloc bt in
      let nbe = analyse_type_bloc be in
      AstType.Conditionnelle (nc, nbt, nbe)
    else
      raise (TypeInattendu (tc, Bool))
  | AstTds.TantQue (c, b) ->
    let (tc, nc) = analyse_type_expression c in
    if est_compatible tc Bool then
      let nb = analyse_type_bloc b in
      AstType.TantQue (nc, nb)
    else
      raise (TypeInattendu (tc, Bool))
  | AstTds.Retour (e, info) ->
    let (te, ne) = analyse_type_expression e in
    begin
      match info_ast_to_info info with
      | InfoFun (_, tr, _) ->
        if est_compatible te tr then
          AstType.Retour (ne, info)
        else
          raise (TypeInattendu (te, tr))
      | _ -> failwith "Erreur typage"
    end
  | AstTds.Empty -> AstType.Empty


(* analyse_type_bloc : AstTds.bloc -> AstType.bloc *)
(* Paramètre li : liste d'instructions à analyser *)
(* Vérifie le bon typage et tranforme le bloc en un bloc de type AstType.bloc *)
(* Erreur si mauvais typage *)
and analyse_type_bloc li =
  List.map analyse_type_instruction li


(* analyse_type_fonction : AstTds.fonction -> AstType.fonction *)
(* Paramètre : la fonction à analyser *)
(* Vérifie le bon typage et tranforme la fonction
en une fonction de type AstType.fonction *)
(* Erreur si mauvais typage *)
let analyse_type_fonction (AstTds.Fonction (t, info, lp, li)) =
  let types_params = List.map fst lp in
  let infos_params = List.map snd lp in
  modifier_type_fonction t types_params info;
  List.iter2 modifier_type_variable types_params infos_params;

  let nli = analyse_type_bloc li in

  AstType.Fonction (info, infos_params, nli)


(* analyser : AstTds.programme -> AstType.programme *)
(* Paramètre : le programme à analyser *)
(* Vérifie le bon typage et tranforme le programme
en un programme de type AstType.programme *)
(* Erreur si mauvais typage *)
let analyser (AstTds.Programme (fonctions, prog)) =
  let nf = List.map analyse_type_fonction fonctions in
  let nb = analyse_type_bloc prog in
  AstType.Programme (nf, nb)