from scripts.asp import ASPProgram
import clingo
PROGRAM = r"""
node(1..6).

person(p1).
truck(t1).
package(pkg1).

road(1,2,normal).
road(2,1,normal).
road(2,3,normal).
road(3,2,normal).
road(4,5,normal).
road(5,4,normal).
road(5,6,normal).
road(6,5,normal).
road(3,4,highway).
road(4,3,highway).

holds(at_person(p1,1),0).
holds(at_truck(t1,2),0).
holds(at_package(pkg1,3),0).

#const maxT=8.
time(0..maxT).
step(0..maxT-1).

%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%% Action choice
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%

{ occurs(move_person(P,From,To,Type),T) :
      person(P), road(From,To,Type),
      holds(at_person(P,From),T) ;

  occurs(board(P,Tr,N),T) :
      person(P), truck(Tr), node(N),
      holds(at_person(P,N),T),
      holds(at_truck(Tr,N),T) ;

  occurs(deboard(P,Tr,N),T) :
      person(P), truck(Tr), node(N),
      holds(in_person_truck(P,Tr),T),
      holds(at_truck(Tr,N),T) ;

  occurs(move_truck(Tr,From,To,Type),T) :
      truck(Tr), road(From,To,Type),
      holds(at_truck(Tr,From),T) ;

  occurs(load(Pkg,Tr,N),T) :
      package(Pkg), truck(Tr), node(N),
      holds(at_package(Pkg,N),T),
      holds(at_truck(Tr,N),T) ;

  occurs(unload(Pkg,Tr,N),T) :
      package(Pkg), truck(Tr), node(N),
      holds(in_package_truck(Pkg,Tr),T),
      holds(at_truck(Tr,N),T)
} <= 1 :- step(T).

%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%% Derived predicates
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%

driver_onboard(Tr,T) :-
    holds(in_person_truck(P,Tr),T).

%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%% Action effects
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%

% 사람이 직접 걷기
holds(at_person(P,To),T+1) :-
    occurs(move_person(P,From,To,Type),T).

neg(at_person(P,From),T+1) :-
    occurs(move_person(P,From,To,Type),T).

% 탑승
holds(in_person_truck(P,Tr),T+1) :-
    occurs(board(P,Tr,N),T).

neg(at_person(P,N),T+1) :-
    occurs(board(P,Tr,N),T).

% 하차
holds(at_person(P,N),T+1) :-
    occurs(deboard(P,Tr,N),T).

neg(in_person_truck(P,Tr),T+1) :-
    occurs(deboard(P,Tr,N),T).

% 트럭 이동
holds(at_truck(Tr,To),T+1) :-
    occurs(move_truck(Tr,From,To,Type),T).

neg(at_truck(Tr,From),T+1) :-
    occurs(move_truck(Tr,From,To,Type),T).

% 적재
holds(in_package_truck(Pkg,Tr),T+1) :-
    occurs(load(Pkg,Tr,N),T).

neg(at_package(Pkg,N),T+1) :-
    occurs(load(Pkg,Tr,N),T).

% 하역
holds(at_package(Pkg,N),T+1) :-
    occurs(unload(Pkg,Tr,N),T).

neg(in_package_truck(Pkg,Tr),T+1) :-
    occurs(unload(Pkg,Tr,N),T).

%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%% Inertia
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%

holds(at_person(P,N),T+1) :-
    holds(at_person(P,N),T),
    not neg(at_person(P,N),T+1),
    time(T), T < maxT.

holds(in_person_truck(P,Tr),T+1) :-
    holds(in_person_truck(P,Tr),T),
    not neg(in_person_truck(P,Tr),T+1),
    time(T), T < maxT.

holds(at_truck(Tr,N),T+1) :-
    holds(at_truck(Tr,N),T),
    not neg(at_truck(Tr,N),T+1),
    time(T), T < maxT.

holds(at_package(Pkg,N),T+1) :-
    holds(at_package(Pkg,N),T),
    not neg(at_package(Pkg,N),T+1),
    time(T), T < maxT.

holds(in_package_truck(Pkg,Tr),T+1) :-
    holds(in_package_truck(Pkg,Tr),T),
    not neg(in_package_truck(Pkg,Tr),T+1),
    time(T), T < maxT.

%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%% State constraints
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%

:- holds(at_person(P,N1),T), holds(at_person(P,N2),T), N1 != N2.
:- holds(at_truck(Tr,N1),T), holds(at_truck(Tr,N2),T), N1 != N2.
:- holds(at_package(Pkg,N1),T), holds(at_package(Pkg,N2),T), N1 != N2.
:- holds(in_package_truck(Pkg,Tr1),T), holds(in_package_truck(Pkg,Tr2),T), Tr1 != Tr2.
:- holds(at_package(Pkg,N),T), holds(in_package_truck(Pkg,Tr),T).
:- holds(at_person(P,N),T), holds(in_person_truck(P,Tr),T).
:- holds(in_person_truck(P,Tr1),T), holds(in_person_truck(P,Tr2),T), Tr1 != Tr2.

%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%% Action preconditions / feasibility
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%

:- occurs(move_person(P,From,To,Type),T), holds(in_person_truck(P,Tr),T).

:- occurs(board(P,Tr,N),T), not holds(at_person(P,N),T).
:- occurs(board(P,Tr,N),T), not holds(at_truck(Tr,N),T).
:- occurs(board(P,Tr,N),T), holds(in_person_truck(P,Tr),T).

:- occurs(deboard(P,Tr,N),T), not holds(in_person_truck(P,Tr),T).
:- occurs(deboard(P,Tr,N),T), not holds(at_truck(Tr,N),T).

:- occurs(move_truck(Tr,From,To,Type),T), not driver_onboard(Tr,T).

:- occurs(load(Pkg,Tr,N),T), not holds(at_package(Pkg,N),T).
:- occurs(load(Pkg,Tr,N),T), not holds(at_truck(Tr,N),T).
:- occurs(load(Pkg,Tr,N),T), not driver_onboard(Tr,T).

:- occurs(unload(Pkg,Tr,N),T), not holds(in_package_truck(Pkg,Tr),T).
:- occurs(unload(Pkg,Tr,N),T), not holds(at_truck(Tr,N),T).
:- occurs(unload(Pkg,Tr,N),T), not driver_onboard(Tr,T).

%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%% Goal
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%

goal_reached :- holds(at_package(pkg1,6),maxT).
:- not goal_reached.

%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%% Output
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%

#minimize { 1,T,A : occurs(A,T) }.
#show occurs/2.
"""

def generate_possible_worlds(program):
    # ctl = clingo.Control(["0"])
    ctl = clingo.Control(["0", "--opt-mode=optN"])
    ctl.add("base", [], program)
    ctl.ground([("base", [])])

    worlds = []

    def on_model(model):
        atoms = model.symbols(shown=True)
        worlds.append(atoms)

    ctl.solve(on_model=on_model)

    return worlds


def main():
    asp = ASPProgram()

    # asp.add_fact("human(alice)")
    # asp.add_fact("human(changmin)")
    # asp.add_fact("human(aram)")
    # asp.add_fact("human(backgu)")
    # asp.add_fact("female(aram)")
    # asp.add_fact("female(alice)")
    # asp.add_fact("male(backgu)")
    # asp.add_fact("male(changmin)")
    
    # # asp.add_rule("love(X, Y) :- male(X), female(Y)")
    # asp.add_rule("{love(X,Y)} :- male(X), female(Y)")
    # asp.add_rule(":- love(X,Y1), love(X,Y2), Y1 != Y2")
    # asp.add_rule(":- love(X1,Y), love(X2,Y), X1 != X2")
    # # asp.add_rule()
    
    # # asp.add_rule("flies(X) :- bird(X), not -flies(X)")
    # # asp.add_rule("-flies(X) :- penguin(X)")
    # # asp.add_rule("-flies(X) :- human(X)")

    program = asp.build()
    
    
    worlds = generate_possible_worlds(program=PROGRAM)

    for i, w in enumerate(worlds):
        print(f"\nWorld {i}:")
        for atom in w:
            print(" ", atom)

            
if __name__ == "__main__":
    main()