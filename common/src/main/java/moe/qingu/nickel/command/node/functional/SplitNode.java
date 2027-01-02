/*
 * Copyright 2025 QiguaiAAAA
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2025 QiguaiAAAA
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.command.node.functional;

import com.google.common.collect.ImmutableList;
import it.unimi.dsi.fastutil.objects.Reference2ReferenceLinkedOpenHashMap;
import it.unimi.dsi.fastutil.objects.Reference2ReferenceMap;
import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.context.CommandContext;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.claim.Claimer;
import moe.qingu.nickel.neume.RestNeume;
import moe.qingu.nickel.reader.InputReader;
import moe.qingu.nickel.command.suggestor.Suggestion;
import moe.qingu.nickel.text.Texts;
import moe.qingu.nickel.text.builder.TextBuilder;
import moe.qingu.nickel.command.context.ExecuteContext;
import moe.qingu.nickel.command.context.SuggestContext;
import moe.qingu.nickel.command.exception.syntax.NickelSyntaxException;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.node.IDocumentaryNode;
import moe.qingu.nickel.command.node.StemNode;
import moe.qingu.nickel.command.branch.CommandBranch;
import moe.qingu.nickel.command.branch.SplitCommandBranch;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import java.util.*;
import java.util.stream.Collectors;

/**
 * @author QiguaiAAAA
 */
public final class SplitNode<S,B> extends StemNode<S,B> implements IDocumentaryNode<S,B> {
    private final @Nonnull ImmutableList<Choice<S, B>> choices;
    private final @Nonnull Reference2ReferenceMap<ICommandNode<? super S,? super B>,CommandBranch> branchMap = new Reference2ReferenceLinkedOpenHashMap<>();
    private SplitCommandBranch curBranch;
    private TextBuilder<?> document = Texts.plain("todo");

    public SplitNode(@Nonnull final List<Choice<S, B>> choices,
                     @Nullable final ICommandNode<? super S, ? super B> childNode) {
        super(childNode);
        this.choices = ImmutableList.copyOf(choices);
    }

    @Nullable
    private ICommandNode<? super S,? super B> findNextNode(@Nonnull final InputReader<? extends S> input){
        final int cur = input.getCursor();
        for(final @Nonnull Choice<S, B> choice: choices){
            try {
                if(choice.claims(input).isReasonable()) return choice.node;
            }finally {
                input.setCursor(cur);
            }
        }
        return childNode;
    }

    @Override
    public void execute(@Nonnull final InputReader<? extends S> input,
                        @Nonnull final ExecuteContext<? extends S> context) throws NickelException {
        final @Nullable ICommandNode<? super S,? super B> node = findNextNode(input);
        if(node == null) throw new NickelSyntaxException(curBranch,this);
        final CommandBranch branch = branchMap.get(node);
        if(branch == null || branch == curBranch) context.enter(node);
        else try (final @Nonnull CommandContext.ContextStack<?> ignored = context.enter(branch)){
            context.enter(node);
        }
    }


    @Nullable
    @Override
    public Suggestion suggest(@Nonnull final InputReader<? extends S> input,
                              @Nonnull final SuggestContext<? extends S,? extends B> context) throws NickelException {
        final int cur = input.getCursor();
        final ArrayList<ICommandNode<? super S,? super B>> nodes = new ArrayList<>();
        @Nonnull ClaimResult res = ClaimResult.NO;
        for(final @Nonnull Choice<S, B> choice: choices){
            try {
                res = choice.claims(input);
                if(res == ClaimResult.NO) continue;
                nodes.add(choice.node);
                if(res == ClaimResult.YES) break;
            }finally {
                input.setCursor(cur);
            }
        }
        if(childNode != null && res != ClaimResult.YES) nodes.add(childNode);
        if (nodes.isEmpty()) return null;
        else if(nodes.size() == 1){
            return suggestFromNode(context, nodes.get(0));
        }else {
            return new Suggestion(this, nodes.stream()
                    .map(node ->{
                        try {
                            return suggestFromNode(context, node);
                        } catch (final @Nonnull NickelException e) {
                            return null;
                        }
                    })
                    .filter(Objects::nonNull)
                    .map(Suggestion::getSuggestions)
                    .flatMap(List::stream)
                    .map(String::trim)
                    .filter(s -> !s.isEmpty())
                    .distinct()
                    .sorted()
                    .collect(Collectors.toList()));
        }
    }

    @Nullable
    private Suggestion suggestFromNode(final @Nonnull SuggestContext<? extends S, ? extends B> context,
                                       final @Nonnull ICommandNode<? super S, ? super B> node) throws NickelException {
        final @Nullable CommandBranch branch = branchMap.get(node);
        if(branch == null || branch == curBranch) return context.enter(node);
        try (final @Nonnull CommandContext.ContextStack<?> ignored = context.enter(branch)){
            return context.enter(node);
        }
    }

    @Override
    public boolean isRouter() {
        return true;
    }

    @Nonnull
    @Override
    public SplitCommandBranch branch() {
        this.choices.forEach(choice -> branchMap.computeIfAbsent(choice.node, k -> {
            final @Nonnull CommandBranch branch = choice.node.branch();
            if(choice.claimer != null) branch.concat(RestNeume.unknown());
            return branch;
        }));

        final @Nullable CommandBranch defaultBranch = childNode == null?null:childNode.branch();
        if(defaultBranch != null) branchMap.put(childNode,defaultBranch);

        this.curBranch = new SplitCommandBranch(branchMap.values());
        return this.curBranch;
    }

    @Nonnull
    @Override
    public ClaimResult claim(@Nonnull final InputReader<? extends S> input) {
        final @Nullable ICommandNode<? super S, ?> node = findNextNode(input);
        if(node == null) return ClaimResult.YES; // <>
        return node.claim(input);
    }

    @Nonnull
    @Override
    public TextBuilder<?> getDocument() {
        return document;
    }

    public static final class Choice<S,B>{
        private final @Nonnull ICommandNode<? super S,? super B> node;
        private final @Nullable Claimer<? super S> claimer;

        public Choice(@Nonnull final ICommandNode<? super S, ? super B> node,
                      @Nullable final Claimer<? super S> claimer) {
            this.node = Objects.requireNonNull(node);
            this.claimer = Objects.requireNonNull(claimer);
        }

        @Nonnull
        private ClaimResult claims(final @Nonnull InputReader<? extends S> input){
            if(claimer != null){
                input.skipWhitespaces();
                if(!input.canRead()) return ClaimResult.UNKNOWN;
                return claimer.judge(input);
            }
            else return node.claim(input);
        }
    }
}
