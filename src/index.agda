{-# OPTIONS --safe #-}

-- ----------------------------------------
-- Formalized Run-Time Analysis of Active Learning -- Coalgebraically in Agda
-- Anonymous Author(s)
-- ----------------------------------------
-- The source tarball can be downloaded via:
--
-- https://mat.nfshost.com/icalp-agda-sub/run-time-active-learning-agda.tar.gz

import Apartness
import Auxiliary-Definitions
import Finite
import Partial-Map
import ListBisect
import Utils
import Polynomial-vs-Exponential-Growth

-- Automata models:
import Mealy
import Moore
import DFA

import DFA-Examples.Password-DFA -- example of DFAs with singleton languages

-- General definitions of a learning game, learners, and teachers:
import Game-Basics
import Game-Definitions

-- The main theorem for verifying the run-time bound and thus also
-- the correctness of a learning algorithm:
import Learner-Correctness

-- ------------------------------------
-- Instances of the natural number ℕ guessing game:
-- ------------------------------------
import NatLearning
import NatExamples.LinearLearner
import NatExamples.SimpleLogLearner
import NatExamples.LogLearner
import NatExamples.AdversarialTeacher
import NatExamples.HonestTeacher
import NatExamples.GuessingLearner

-- ------------------------------------
-- Game definitions for other types of automata:
-- ------------------------------------
-- Deterministic Finite Automata:
import DFALearning
import DFA-Examples.Enumerator
import DFA-CE-Size-Learning
import DFA-Restricted-Learning
import DFA-Examples.DFA-Restricted-Bound
-- Mealy machines:
import MealyLearning

